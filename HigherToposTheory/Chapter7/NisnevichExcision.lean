module

public import HigherToposTheory.Chapter5.StrictKanRectification
public import HigherToposTheory.Chapter6.RepresentedSiteLimits
public import HigherToposTheory.Chapter6.StrictPushoutSquares
public import HigherToposTheory.Chapter7.NisnevichHomotopyDimension
public import HigherToposTheory.Chapter7.NisnevichSmallSite
public import HigherToposTheory.Chapter7.SkyscraperSheaves
public import HigherToposTheory.Chapter7.StrictSheafMayerVietoris

import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
import HigherToposTheory.Chapter7.SpacesConnectivity
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter6.RepresentedConeLocality
import all HigherToposTheory.Chapter6.RepresentedSiteLimits
import all HigherToposTheory.Chapter6.StrictPushoutSquares
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.StrictSheafMayerVietoris

/-!
# Nisnevich excision for ∞-sheaves of spaces

We prove that every Nisnevich ∞-sheaf `F ∈ nisnevichSheaves X` on a locally Noetherian scheme `X`
rectifies to a Nisnevich Kan sheaf (`IsNisnevichKanSheaf`) on `EtaleQc X`:

1. `isWeaklyContractible_kanValue_bot`: `F(⊥)` is weakly contractible, because the empty sieve
   covers `EtaleQc.bot X` (`bot_mem_nisnevichEtaleQcTopology`).
2. `isPushoutSquare_discreteKan_of_mono`: any set-theoretic pushout along an injection induces a
   pushout square of discrete spaces in `spaces.{u}` (via `isPushoutSquare_commSquareDiagram`).
3. `isColimitDiagram_discretePresheaf_pushout`: for a commutative square in a small category `C`
   whose vertical leg `a ⟶ c` is monic, the square of discrete representables
   `j(a) → j(b), j(c) → discretePresheaf (pushout (yoneda.map fst) (yoneda.map snd))` is a pushout
   square in `presheaves (nerve C)`.
4. `isLocal_pushoutComparison_of_mem_nisnevichSheaves`: for a Nisnevich distinguished square
   `(j : W ⟶ U, p : V ⟶ U)` in `EtaleQc X`, ordinary Nisnevich Mayer–Vietoris descent
   (`NisnevichMayerVietoris.isPullback_coverSquare_op_map`) implies that left-exact sheafification
   `L` inverts the comparison map `discretePresheaf P₀ ⟶ j(U)`, so every `F ∈ nisnevichSheaves X`
   is local with respect to it.
5. `isNisnevichKanSheaf_of_strictKanDiagramNerve` and
   `exists_strictNisnevichKanSheaf_of_mem_nisnevichSheaves`: every `F ∈ nisnevichSheaves X` admits
   a strict Kan-complex presheaf `G : (SmallEtaleQc X)ᵒᵖ ⥤ SSet.{u}` homotopic to `F.val` such
   that `(equivSmallEtaleQc X).functor.op ⋙ G` satisfies `IsNisnevichKanSheaf`.

Source: [HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767)
(April 9, 2017, printed p. 749).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EnrichedCategory HomotopicalAlgebra
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.NisnevichBinaryDescent
open HigherToposTheory.NisnevichDistinguishedSquare
open HigherToposTheory.NisnevichHomotopyDimension
open HigherToposTheory.NisnevichSmallSite
open HigherToposTheory.OrdinarySiteSheaves
open HigherToposTheory.OrdinarySiteInternalTruncation
open HigherToposTheory.OrdinaryTruncatedPresheaves
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.NisnevichExcision

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Weak contractibility on the empty scheme -/

section Bot

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The empty sieve covers the image of `EtaleQc.bot X` in `SmallEtaleQc X`. -/
theorem bot_mem_smallNisnevichTopology :
    (⊥ : Sieve ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X))) ∈
      smallNisnevichTopology X ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)) := by
  have : (equivSmallEtaleQc X).inverse.IsCoverDense (nisnevichEtaleQcTopology X) := by
    refine ⟨fun U ↦ (nisnevichEtaleQcTopology X).superset_covering ?_
      ((nisnevichEtaleQcTopology X).top_mem U)⟩
    intro V f _
    exact ⟨⟨(equivSmallEtaleQc X).functor.obj U, f ≫ (equivSmallEtaleQc X).unitIso.hom.app U,
      (equivSmallEtaleQc X).unitIso.inv.app U, by simp⟩⟩
  rw [smallNisnevichTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  let e : (equivSmallEtaleQc X).inverse.obj ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)) ≅
      EtaleQc.bot X := (equivSmallEtaleQc X).unitIso.symm.app (EtaleQc.bot X)
  intro K _ t
  exact (IsEmpty.false ((initial.to (∅ : Scheme.{u})) ((t ≫ e.hom.hom.left)
    (IsLocalRing.closedPoint K)))).elim

/-- Every Nisnevich ∞-sheaf has weakly contractible value on the empty scheme. -/
theorem isWeaklyContractible_kanValue_bot
    (F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    IsWeaklyContractible (presheaves.kanValue F.val
      (nerveVertex ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)))).obj := by
  have hLoc : LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (nisnevichInfinityTopology X))
      F.val := (SiteSheaves.mem_sheavesOnSite_iff (nisnevichInfinityTopology X) F.val).1 F.property
  have hBot : (⊥ : ObjectSieve (nerveVertex ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)))) ∈
      (nisnevichInfinityTopology X).sieves _ := by
    rw [← SiteSheaves.emptyCoverSieve_obj_mk, nisnevichInfinityTopology]
    change (SiteSheaves.emptyCoverSieve
      ((infinityGrothendieckTopologyNerveEquiv (SmallEtaleQc X)).symm (smallNisnevichTopology X))).obj
        (HomotopyCategory.mk (ComposableArrows.mk₀ ((equivSmallEtaleQc X).functor.obj (EtaleQc.bot X))))
    rw [SiteSheaves.emptyCoverSieve_nerve_iff]
    exact bot_mem_smallNisnevichTopology
  refine SiteSheaves.isWeaklyContractible_kanValue_of_isLocal
    (W := SiteSheaves.coveringSubobjectMaps (nisnevichInfinityTopology X))
    (fun c hc ↦ by
      obtain ⟨w, hm, hw⟩ := SiteSheaves.exists_correspondsToSieve_bot c
      exact ⟨w, ⟨hm, c, ⊥, hc, hw⟩, hw⟩)
    hLoc hBot

end Bot

/-! ### Section 2: Pushout squares of discrete Kan complexes and discrete presheaves -/

section DiscretePushout

/-- Helper: `uncurry` commutes with `(pre i).app Y`. -/
private theorem uncurry_pre_app {A B C Y : SSet.{u}} (i : A ⟶ B) (g : C ⟶ (ihom B).obj Y) :
    uncurry (g ≫ (pre i).app Y) = (i ▷ C) ≫ uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

/-- Helper: `discreteKanFunctor` sends monomorphisms in `Type u` to monomorphisms in `SSet.{u}`. -/
private theorem mono_discreteKanFunctor_map {A B : Type u} (f : A ⟶ B) [Mono f] :
    Mono (discreteKanFunctor.map f).hom := by
  have hinj : Function.Injective f := (CategoryTheory.mono_iff_injective f).1 inferInstance
  have : ∀ n : SimplexCategoryᵒᵖ, Mono ((discreteKanFunctor.map f).hom.app n) :=
    fun _ ↦ (CategoryTheory.mono_iff_injective _).2 hinj
  exact NatTrans.mono_of_mono_app _

/-- Helper: `SimplicialObject.const (Type u)` preserves pushouts. -/
private theorem isPushout_const_sset {A B C D : Type u}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (hp : IsPushout f g h k) :
    IsPushout ((SimplicialObject.const (Type u)).map f)
      ((SimplicialObject.const (Type u)).map g)
      ((SimplicialObject.const (Type u)).map h)
      ((SimplicialObject.const (Type u)).map k) :=
  hp.map (SimplicialObject.const (Type u))

/-- Helper: for any pushout `A → B, A → C, B → D, C → D` in `SSet.{u}` and any `Z : SSet.{u}`,
`ihom(-, Z)` sends it to a pullback square in `SSet.{u}`. -/
private theorem isPullback_pre_of_isPushout {A B C D Z : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (hp : IsPushout f g h k) :
    IsPullback ((pre k).app Z) ((pre h).app Z) ((pre g).app Z) ((pre f).app Z) := by
  have hw : (pre k).app Z ≫ (pre g).app Z = (pre h).app Z ≫ (pre f).app Z := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre_app, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
      ← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight, hp.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ curry ((hp.map (MonoidalCategory.tensorRight s.pt)).desc (uncurry s.snd) (uncurry s.fst) (by
      have h1 := congrArg uncurry s.condition
      rw [uncurry_pre_app, uncurry_pre_app] at h1
      exact h1.symm)))
    (fun s ↦ by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry]
      exact (hp.map (MonoidalCategory.tensorRight s.pt)).inr_desc _ _ _)
    (fun s ↦ by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry]
      exact (hp.map (MonoidalCategory.tensorRight s.pt)).inl_desc _ _ _)
    (fun s m hm1 hm2 ↦ by
      apply uncurry_injective
      rw [uncurry_curry]
      have hPush := hp.map (MonoidalCategory.tensorRight s.pt)
      apply hPush.hom_ext
      · calc (h ▷ s.pt) ≫ uncurry m
            = uncurry (m ≫ (pre h).app Z) := (uncurry_pre_app h m).symm
          _ = uncurry s.snd := congrArg uncurry hm2
          _ = (h ▷ s.pt) ≫ hPush.desc (uncurry s.snd) (uncurry s.fst) _ :=
                (hPush.inl_desc _ _ _).symm
      · calc (k ▷ s.pt) ≫ uncurry m
            = uncurry (m ≫ (pre k).app Z) := (uncurry_pre_app k m).symm
          _ = uncurry s.fst := congrArg uncurry hm1
          _ = (k ▷ s.pt) ≫ hPush.desc (uncurry s.snd) (uncurry s.fst) _ :=
                (hPush.inr_desc _ _ _).symm))

/-- Helper: `SSet.uliftFunctor` preserves pullbacks. -/
private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L}
    {a : K ⟶ M} {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) :=
  h.map SSet.uliftFunctor.{u + 1, u}

/-- Helper: functoriality of `commSquareDiagram` under postcomposition by a functor `F`. -/
private theorem commSquareDiagram_comp {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {P A B S : C} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (w : fst ≫ f = snd ≫ g) :
    commSquareDiagram.{u + 1} (F.map fst) (F.map snd) (F.map f) (F.map g)
        (by rw [← F.map_comp, ← F.map_comp, w]) =
      commSquareDiagram.{u + 1} fst snd f g w ⋙ F := by
  let L := commSquareDiagram.{u + 1} (F.map fst) (F.map snd) (F.map f) (F.map g)
    (by rw [← F.map_comp, ← F.map_comp, w])
  let R := commSquareDiagram.{u + 1} fst snd f g w ⋙ F
  have h1 : ∀ h : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 0)⟩, L.map h = R.map h := fun h ↦ by
    dsimp only [L, R, Functor.comp_map]
    rw [commSquareDiagram_map₁, commSquareDiagram_map₁]
  have h2 : ∀ h : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(0, 1)⟩, L.map h = R.map h := fun h ↦ by
    dsimp only [L, R, Functor.comp_map]
    rw [commSquareDiagram_map₂, commSquareDiagram_map₂]
  have h3 : ∀ h : (⟨(1, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩, L.map h = R.map h := fun h ↦ by
    dsimp only [L, R, Functor.comp_map]
    rw [commSquareDiagram_map₃, commSquareDiagram_map₃]
  have h4 : ∀ h : (⟨(0, 1)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩, L.map h = R.map h := fun h ↦ by
    dsimp only [L, R, Functor.comp_map]
    rw [commSquareDiagram_map₄, commSquareDiagram_map₄]
  have h5 : ∀ h : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩, L.map h = R.map h := fun h ↦ by
    let a : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
    let b : (⟨(1, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
    obtain rfl : h = a ≫ b := Subsingleton.elim _ _
    rw [L.map_comp, R.map_comp, h1, h3]
  refine CategoryTheory.Functor.ext (fun s ↦ ?_) (fun {s₁ s₂} hij ↦ ?_)
  · obtain ⟨⟨p, q⟩⟩ := s; fin_cases p <;> fin_cases q <;> rfl
  · by_cases hEq : s₁ = s₂
    · subst hEq; obtain rfl : hij = 𝟙 _ := Subsingleton.elim _ _; simp
    · obtain ⟨⟨p₁, q₁⟩⟩ := s₁; obtain ⟨⟨p₂, q₂⟩⟩ := s₂
      have hle : (p₁, q₁) ≤ (p₂, q₂) := ULift.up_le.1 (leOfHom hij)
      have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hEq (by rw [h])
      have hcases :
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 0)) ∨
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (0, 1)) ∨
          ((p₁, q₁) = (1, 0) ∧ (p₂, q₂) = (1, 1)) ∨
          ((p₁, q₁) = (0, 1) ∧ (p₂, q₂) = (1, 1)) ∨
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 1)) := by
        revert hle hne; decide +revert
      rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · cases Prod.mk.inj h1' with | intro a b =>
          subst a b; cases Prod.mk.inj h2' with | intro c d => subst c d; simpa [L, R] using h1 hij
      · cases Prod.mk.inj h1' with | intro a b =>
          subst a b; cases Prod.mk.inj h2' with | intro c d => subst c d; simpa [L, R] using h2 hij
      · cases Prod.mk.inj h1' with | intro a b =>
          subst a b; cases Prod.mk.inj h2' with | intro c d => subst c d; simpa [L, R] using h3 hij
      · cases Prod.mk.inj h1' with | intro a b =>
          subst a b; cases Prod.mk.inj h2' with | intro c d => subst c d; simpa [L, R] using h4 hij
      · cases Prod.mk.inj h1' with | intro a b =>
          subst a b; cases Prod.mk.inj h2' with | intro c d => subst c d; simpa [L, R] using h5 hij

/-- Explicit functor `KanCat.{u} ⥤ ForgetEnrichment SSet.{u} KanCat.{u}` that is definitionally
`ForgetEnrichment.of SSet.{u}` on objects. -/
private def kanToForget : KanCat.{u} ⥤ ForgetEnrichment SSet.{u} KanCat.{u} where
  obj X := ForgetEnrichment.of SSet.{u} X
  map f := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)
  map_id X := by
    change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (𝟙 X)) =
      ForgetEnrichment.homOf SSet.{u} (eId SSet.{u} X)
    rw [eHomEquiv_id]
  map_comp f g := by
    change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (f ≫ g)) =
      ForgetEnrichment.homOf SSet.{u} _
    rw [eHomEquiv_comp]
    rfl

/-- Helper: on `KanCat.{u}`, `eHomWhiskerRight SSet.{u}` agrees with `MonoidalClosed.pre`. -/
private theorem eHomWhiskerRight_kanCat {X Y : KanCat.{u}} (f : X ⟶ Y) (Z : KanCat.{u}) :
    eHomWhiskerRight SSet.{u} (kanToForget.map f) (kanToForget.obj Z) =
      (MonoidalClosed.pre f.hom).app Z.obj := by
  change (λ_ ((ihom Y.obj).obj Z.obj)).inv ≫ (eHomEquiv SSet.{u} f) ▷ _ ≫
      eComp SSet.{u} X Y Z = (MonoidalClosed.pre f.hom).app Z.obj
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, s⟩
  rfl

/-- Helper: lifting `ordinaryToSimplicialNerve` on `KanCat.{u}` along
`simplicialNerveEnrichmentULiftIso` recovers the diagram nerve into `spaces.{u}`. -/
private theorem ordinaryToSimplicialNerve_kanCat_ulift {J : Type (u + 1)} [SmallCategory J]
    (G : J ⥤ KanCat.{u}) :
    nerveMap (G ⋙ kanToForget ⋙
        (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} KanCat.{u}).functor) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1}
        (SplitUniverseQuillen.lifted.{u, u + 1} KanCat.{u})) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom =
    ({ app _ := ↾fun c ↦ (c ⋙ G : ComposableArrows KanCat.{u} _)
       naturality _ _ _ := rfl } : nerve J ⟶ nerve KanCat.{u}) ≫
      ordinaryToSimplicialNerve KanCat.{u} := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let H := (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} KanCat.{u}).functor
  let G' := G ⋙ kanToForget
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro c
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport L (nerveSimplexEquiv KanCat.{u} d
      (ordinaryChainSimplex (c ⋙ G' ⋙ H))) =
    enrichedFunctorTransport L (ordinaryChainSimplex (c ⋙ G))
  rw [nerveSimplexEquiv_transport]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro e
  apply ConcreteCategory.hom_ext
  intro t
  let i' : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := i
  let j' : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := j
  let k : i'.as.down ≤ j'.as.down := pathDownLE (i := i') (j := j') (t.down.obj 0)
  let hi := (uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len).obj i
  let hj := (uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len).obj j
  have k' : hi.as.down ≤ hj.as.down := k
  change ((ordinaryChainSimplex (c ⋙ G' ⋙ H)).map hi hj).app e
      (((uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len).map i j).app e t) =
    ULift.up (((ordinaryChainSimplex (c ⋙ G)).map i' j').app e t.down)
  rw [ordinaryChainSimplex_map _ _ _ k', ordinaryChainSimplex_map _ _ _ k]
  let f := G'.map (c.map (homOfLE k))
  change (ForgetEnrichment.homTo SSet.{u + 1} (H.map f)).app e PUnit.unit =
    ULift.up ((eHomEquiv SSet.{u} (G.map (c.map (homOfLE k)))).app e PUnit.unit)
  rw [SplitUniverseQuillen.ordinaryEquiv_homTo]
  rfl

/-- A pushout square of sets along an injection yields a pushout square of discrete spaces in
`spaces.{u}`. -/
theorem isPushoutSquare_discreteKan_of_mono {A B C D : Type u}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} [Mono g]
    (hp : IsPushout f g h k) :
    IsPushoutSquare (squareIsoNerve.{u + 1}.hom ≫
      discreteSpacesDiagram (commSquareDiagram.{u + 1} f g h k hp.w)) := by
  let B₀ := SplitUniverseQuillen.lifted.{u, u + 1} KanCat.{u}
  let L := SSet.uliftFunctor.{u + 1, u}
  let Φ : Type u ⥤ ForgetEnrichment SSet.{u + 1} B₀ :=
    discreteKanFunctor.{u} ⋙ kanToForget ⋙
      (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} KanCat.{u}).functor
  have hKan : ∀ x y : B₀, (x ⟶[SSet.{u + 1}] y).KanComplex := fun x y ↦
    (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x y)
  have hMono_gS : Mono (discreteKanFunctor.map g).hom := mono_discreteKanFunctor_map g
  have hpS : IsPushout (discreteKanFunctor.map f).hom (discreteKanFunctor.map g).hom
      (discreteKanFunctor.map h).hom (discreteKanFunctor.map k).hom :=
    isPushout_const_sset hp
  have hw : Φ.map f ≫ Φ.map h = Φ.map g ≫ Φ.map k := by
    rw [← Φ.map_comp, ← Φ.map_comp, hp.w]
  have hWh : ∀ (z : ForgetEnrichment SSet.{u + 1} B₀) {X Y : Type u} (m : X ⟶ Y),
      eHomWhiskerRight SSet.{u + 1} (Φ.map m) z =
        L.map ((MonoidalClosed.pre (discreteKanFunctor.map m).hom).app
          ((ForgetEnrichment.to SSet.{u + 1} z : B₀) : KanCat.{u}).obj) := by
    intro z X Y m
    let Z : KanCat.{u} := (ForgetEnrichment.to SSet.{u + 1} z : B₀)
    have h1 := SplitUniverseQuillen.whiskerRight_map.{u, u + 1} KanCat.{u}
      (kanToForget.map (discreteKanFunctor.map m)) (kanToForget.obj Z)
    exact h1.trans (congrArg L.map (eHomWhiskerRight_kanCat (discreteKanFunctor.map m) Z))
  have hPushB₀ : IsPushoutSquare (squareIsoNerve.{u + 1}.hom ≫
      nerveMap (commSquareDiagram.{u + 1} (Φ.map f) (Φ.map g) (Φ.map h) (Φ.map k) hw) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} B₀)) := by
    refine isPushoutSquare_commSquareDiagram hKan hw (fun z ↦ ?_) (fun z ↦ ?_)
    · rw [hWh z g]
      let Z : KanCat.{u} := (ForgetEnrichment.to SSet.{u + 1} z : B₀)
      have : Z.obj.KanComplex := Z.property
      have : Fibration ((MonoidalClosed.pre (discreteKanFunctor.map g).hom).app Z.obj) :=
        inferInstance
      exact SplitUniverseQuillen.fibration_ulift.{u, u + 1} _
    · refine ⟨_, eHomWhiskerRight SSet.{u + 1} (Φ.map k) z,
        eHomWhiskerRight SSet.{u + 1} (Φ.map h) z, 𝟙 _, ?_,
        hasSimplicialHomotopyInverse_of_isIso (𝟙 _),
        Category.id_comp _, Category.id_comp _⟩
      rw [hWh z k, hWh z h, hWh z g, hWh z f]
      exact isPullback_uliftFunctor (isPullback_pre_of_isPushout hpS)
  -- Transport along `simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u} : N(B₀) ≅ spaces.{u}`.
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  have : (simplicialNerveFunctor.obj B₀).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} B₀) _ _ hKan
  have he : SimplicialMap.IsCategoricalEquivalence e.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  have hPushSpaces : IsPushoutSquare ((squareIsoNerve.{u + 1}.hom ≫
      nerveMap (commSquareDiagram.{u + 1} (Φ.map f) (Φ.map g) (Φ.map h) (Φ.map k) hw) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} B₀)) ≫ e.hom) :=
    (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _).symm)).2
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence he _).2 hPushB₀)
  have hDiag : commSquareDiagram.{u + 1} (Φ.map f) (Φ.map g) (Φ.map h) (Φ.map k) hw =
      (commSquareDiagram.{u + 1} f g h k hp.w ⋙ discreteKanFunctor.{u}) ⋙
        kanToForget ⋙
        (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} KanCat.{u}).functor :=
    commSquareDiagram_comp Φ hp.w
  have hEq : (squareIsoNerve.{u + 1}.hom ≫
      nerveMap (commSquareDiagram.{u + 1} (Φ.map f) (Φ.map g) (Φ.map h) (Φ.map k) hw) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} B₀)) ≫ e.hom =
      squareIsoNerve.{u + 1}.hom ≫
        discreteSpacesDiagram (commSquareDiagram.{u + 1} f g h k hp.w) := by
    rw [hDiag, Category.assoc, Category.assoc, ordinaryToSimplicialNerve_kanCat_ulift]
    rfl
  rwa [hEq] at hPushSpaces

/-- Local copy of `AsSmall.{u + 1} Cᵒᵖ` matching `IndOrdinaryCategories.LiftedOp`. -/
abbrev LiftedOpCat (C : Type u) [SmallCategory C] : Type (u + 1) := AsSmall.{u + 1} Cᵒᵖ

/-- Local copy of `IndOrdinaryCategories.indexIso`. -/
def indexIsoCat (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op ≅ nerve (LiftedOpCat C) :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso C).symm ≪≫ nerveAsSmallIso Cᵒᵖ

/-- Given a commutative square `H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u)` of presheaves of sets,
package it as a square `Δ[1] ⊗ Δ[1] ⟶ presheaves (nerve C)` of discrete presheaves. -/
def discretePresheafSquare {C : Type u} [SmallCategory C]
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u)) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ printedPresheaves (nerve C) :=
  let D : (LiftedOpCat C) × SquarePoset.{u + 1} ⥤ Type u :=
    { obj := fun ⟨x, s⟩ ↦ (H.obj s).obj (AsSmall.down.obj x)
      map := fun {x y} f ↦ (H.obj x.2).map (AsSmall.down.map f.1) ≫ (H.map f.2).app (AsSmall.down.obj y.1)
      map_id := fun ⟨x, s⟩ ↦ by
        change (H.obj s).map (AsSmall.down.map (𝟙 x)) ≫ (H.map (𝟙 s)).app (AsSmall.down.obj x) = _
        rw [AsSmall.down.map_id, (H.obj s).map_id, H.map_id, NatTrans.id_app, Category.comp_id]
      map_comp := fun {x y z} f g ↦ by
        change (H.obj x.2).map (AsSmall.down.map (f.1 ≫ g.1)) ≫
            (H.map (f.2 ≫ g.2)).app (AsSmall.down.obj z.1) = _
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        congr 1
        rw [← Category.assoc, (H.map f.2).naturality, Category.assoc] }
  let nerveProd : nerve (LiftedOpCat C) ⊗ nerve SquarePoset.{u + 1} ⟶
      nerve ((LiftedOpCat C) × SquarePoset.{u + 1}) :=
    { app := fun n ↦ TypeCat.ofHom fun p ↦
        let c₁ : ComposableArrows (LiftedOpCat C) n.unop.len :=
          (CartesianMonoidalCategory.fst (nerve (LiftedOpCat C)) (nerve SquarePoset.{u + 1})).app n p
        let c₂ : ComposableArrows SquarePoset.{u + 1} n.unop.len :=
          (CartesianMonoidalCategory.snd (nerve (LiftedOpCat C)) (nerve SquarePoset.{u + 1})).app n p
        { obj := fun i ↦ (c₁.obj i, c₂.obj i)
          map := fun h ↦ (c₁.map h, c₂.map h)
          map_id := fun i ↦ Prod.ext (c₁.map_id i) (c₂.map_id i)
          map_comp := fun h₁ h₂ ↦ Prod.ext (c₁.map_comp h₁ h₂) (c₂.map_comp h₁ h₂) }
      naturality := fun _ _ _ ↦ rfl }
  MonoidalClosed.curry (((indexIsoCat C).hom ⊗ₘ squareIsoNerve.{u + 1}.hom) ≫
    nerveProd ≫ discreteSpacesDiagram D)

/-- Evaluating `discretePresheafSquare H` at a vertex `s : SquarePoset.{u + 1}` recovers
`discretePresheaf (H.obj s)`. -/
theorem discretePresheafSquare_vertex {C : Type u} [SmallCategory C]
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u)) (s : SquarePoset.{u + 1}) :
    (discretePresheafSquare H).app (op ⦋0⦌) (squareIsoNerve.{u + 1}.inv.app (op ⦋0⦌) (nerveVertex s)) =
      discretePresheaf (H.obj s) := by
  apply (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) spaces.{u}).symm.injective
  dsimp only [discretePresheafSquare, discretePresheaf]
  refine (curry_vertex _ _).trans ?_
  rw [Equiv.symm_apply_apply]
  rw [← Category.assoc]
  have h2 : CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (squareIsoNerve.{u + 1}.inv.app (op ⦋0⦌) (nerveVertex s))) ≫
      ((indexIsoCat C).hom ⊗ₘ squareIsoNerve.{u + 1}.hom) =
      (indexIsoCat C).hom ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (nerveVertex s)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
      have hsq : squareIsoNerve.{u + 1}.hom.app (op ⦋0⦌)
          (squareIsoNerve.{u + 1}.inv.app (op ⦋0⦌) (nerveVertex s)) = nerveVertex s := by
        change (squareIsoNerve.{u + 1}.inv ≫ squareIsoNerve.{u + 1}.hom).app (op ⦋0⦌) (nerveVertex s) =
          nerveVertex s
        rw [Iso.inv_hom_id]; rfl
      rw [hsq, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
  rw [h2, Category.assoc]
  congr 1
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
  change (discreteSpaces.app n) _ = (discreteSpaces.app n) _
  congr 1
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {i j} h ↦ ?_)
  change (H.obj s).map (AsSmall.down.map (c.map h)) ≫ (H.map (𝟙 s)).app _ =
    (H.obj s).map (AsSmall.down.map (c.map h))
  rw [H.map_id, NatTrans.id_app, Category.comp_id]

/-- Evaluating `discretePresheafSquare H` at an object `v` of `L(nerve C).op` yields the
discrete-space square `H(-)(x)`. -/
private theorem discretePresheafSquare_eval {C : Type u} [SmallCategory C]
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u))
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) _⦋0⦌) :
    discretePresheafSquare H ≫ evalAtVertex v spaces.{u} =
      squareIsoNerve.{u + 1}.hom ≫
        discreteSpacesDiagram (H ⋙ (evaluation Cᵒᵖ (Type u)).obj
          (AsSmall.down.obj (((indexIsoCat C).hom.app (op ⦋0⦌) v).obj 0))) := by
  dsimp only [discretePresheafSquare]
  rw [comp_evalAtVertex, uncurry_curry]
  let x : LiftedOpCat C := ((indexIsoCat C).hom.app (op ⦋0⦌) v).obj 0
  have hv : (indexIsoCat C).hom.app (op ⦋0⦌) v = nerveVertex x :=
    ComposableArrows.ext₀ rfl
  have h1 : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])) ≫
      ((indexIsoCat C).hom ⊗ₘ squareIsoNerve.{u + 1}.hom) =
      squareIsoNerve.{u + 1}.hom ≫
        CartesianMonoidalCategory.lift (SSet.const (nerveVertex x)) (𝟙 (nerve SquarePoset.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp, hv, SSet.comp_const]
    · simp
  rw [← Category.assoc, h1, Category.assoc]
  congr 1
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
  change (discreteSpaces.app n) _ = (discreteSpaces.app n) _
  congr 1
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {i j} h ↦ ?_)
  change (H.obj (c.obj i)).map (AsSmall.down.map (𝟙 x)) ≫ (H.map (c.map h)).app (AsSmall.down.obj x) =
    (H.map (c.map h)).app (AsSmall.down.obj x)
  rw [AsSmall.down.map_id, (H.obj _).map_id, Category.id_comp]

/-- If `a → b, a ↪ c` is a span in a small category `C` with `snd : a ⟶ c` monic, and
`P₀ = pushout (yoneda.map fst) (yoneda.map snd)`, then the square of discrete presheaves
`discretePresheafSquare` is a pushout square (`IsColimitDiagram`) in `presheaves (nerve C)`. -/
theorem isColimitDiagram_discretePresheaf_pushout {C : Type u} [SmallCategory C]
    {a b c : C} (fst : a ⟶ b) (snd : a ⟶ c) [Mono snd] :
    let H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u) :=
      commSquareDiagram.{u + 1} (yoneda.map fst) (yoneda.map snd)
        (pushout.inl (yoneda.map fst) (yoneda.map snd))
        (pushout.inr (yoneda.map fst) (yoneda.map snd))
        pushout.condition
    IsColimitDiagram (horn20RightConeIsoSquare.{u + 1}.hom ≫ discretePresheafSquare H) := by
  intro H
  have : FunctorToTypes.Small.{u} (horn 2 (0 : Fin 3) : SSet.{u + 1}) := by
    intro d
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((horn 2 (0 : Fin 3) : SSet.{u + 1}).obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  apply (isColimitDiagram_functorSpaces_iff
    (horn20RightConeIsoSquare.{u + 1}.hom ≫ discretePresheafSquare H)).2
  intro v
  change IsColimitDiagram (horn20RightConeIsoSquare.{u + 1}.hom ≫
    (discretePresheafSquare H ≫ evalAtVertex v spaces.{u}))
  rw [discretePresheafSquare_eval]
  let T : C := (AsSmall.down.obj (((indexIsoCat C).hom.app (op ⦋0⦌) v).obj 0)).unop
  let ev := (evaluation Cᵒᵖ (Type u)).obj (op T)
  have hPush_ev : IsPushout ((yoneda.map fst).app (op T)) ((yoneda.map snd).app (op T))
      ((pushout.inl (yoneda.map fst) (yoneda.map snd)).app (op T))
      ((pushout.inr (yoneda.map fst) (yoneda.map snd)).app (op T)) :=
    (IsPushout.of_hasPushout (yoneda.map fst) (yoneda.map snd)).map ev
  have hMono_ev : Mono ((yoneda.map snd).app (op T)) := by
    rw [CategoryTheory.mono_iff_injective]
    intro f g hfg
    exact (cancel_mono snd).1 hfg
  have hPS := isPushoutSquare_discreteKan_of_mono hPush_ev
  have hEq : H ⋙ ev = commSquareDiagram.{u + 1} ((yoneda.map fst).app (op T))
      ((yoneda.map snd).app (op T))
      ((pushout.inl (yoneda.map fst) (yoneda.map snd)).app (op T))
      ((pushout.inr (yoneda.map fst) (yoneda.map snd)).app (op T))
      hPush_ev.w :=
    (commSquareDiagram_comp ev pushout.condition).symm
  rw [hEq]
  exact hPS

end DiscretePushout

/-! ### Section 3: Ordinary Nisnevich Mayer–Vietoris implies ∞-sheaf locality -/

section Locality

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- `SmallEtaleQc X` has pullbacks because it is equivalent to `EtaleQc X`. -/
instance hasPullbacks_smallEtaleQc (X : Scheme.{u}) [IsLocallyNoetherian X] :
    HasPullbacks (SmallEtaleQc X) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equivSmallEtaleQc X).inverse

/-- The equivalence `EtaleQc X ≌ (nerve (SmallEtaleQc X)).HomotopyCategory`. -/
abbrev equivNerveHo (X : Scheme.{u}) :
    EtaleQc X ≌ (nerve (SmallEtaleQc X)).HomotopyCategory :=
  (equivSmallEtaleQc X).trans (nerveOrdinaryEquivalence (SmallEtaleQc X)).symm

/-- Helper: transporting a Grothendieck topology across `equivNerveHo X` identifies
`ordinaryTopologyOnHomotopy (SmallEtaleQc X) (smallNisnevichTopology X)` with
`nisnevichEtaleQcTopology X`. -/
private theorem isSheaf_comp_equivNerveHo
    (H : (nerve (SmallEtaleQc X)).HomotopyCategoryᵒᵖ ⥤ Type u)
    (hH : Presheaf.IsSheaf
      (ordinaryTopologyOnHomotopy (SmallEtaleQc X) (smallNisnevichTopology X)) H) :
    Presheaf.IsSheaf (nisnevichEtaleQcTopology X) ((equivNerveHo X).functor.op ⋙ H) := by
  let I := SmallEtaleQc X
  let eSmall := equivSmallEtaleQc X
  let eN := nerveOrdinaryEquivalence I
  let K := smallNisnevichTopology X
  let Jho := ordinaryTopologyOnHomotopy I K
  have hJho : Jho = eN.functor.inducedTopology K := transportedTopology_eq_induced eN K
  have : eN.inverse.IsDenseSubsite K Jho := by
    rw [hJho]
    exact inferInstanceAs (eN.symm.functor.IsDenseSubsite K (eN.symm.inverse.inducedTopology K))
  have hK : Presheaf.IsSheaf K (eN.inverse.op ⋙ H) :=
    ((eN.sheafCongr Jho K (Type u)).functor.obj ⟨H, hH⟩).property
  have : eSmall.inverse.IsDenseSubsite K (nisnevichEtaleQcTopology X) :=
    inferInstanceAs (eSmall.inverse.IsDenseSubsite
      (eSmall.inverse.inducedTopology (nisnevichEtaleQcTopology X)) (nisnevichEtaleQcTopology X))
  have hE := ((eSmall.sheafCongr (nisnevichEtaleQcTopology X) K (Type u)).inverse.obj
    ⟨eN.inverse.op ⋙ H, hK⟩).property
  exact hE

/-- For a Nisnevich distinguished square `(j : W ⟶ U, p : V ⟶ U)` in `EtaleQc X`, let
`j_ho, p_ho` be its image in `(nerve (SmallEtaleQc X)).HomotopyCategory`, let
`j' = (coordinates _).map j_ho`, `p' = (coordinates _).map p_ho` in `SmallEtaleQc X`, and let
`P₀ = pushout (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p'))`.
Then for every ordinary `ordinaryTopologyOnHomotopy`-sheaf `H` of the form
`(coordinates _).op ⋙ P`, precomposition by `q : P₀ ⟶ yoneda.obj _` is bijective into `P`. -/
theorem bijective_precomp_pushoutDesc_of_nisnevichSheaf {U W V : EtaleQc X}
    (j : W ⟶ U) (p : V ⟶ U) (hDist : IsNisnevichDistinguished j.hom.left p.hom.left)
    (P : (SmallEtaleQc X)ᵒᵖ ⥤ Type u)
    (hP : Presheaf.IsSheaf
      (ordinaryTopologyOnHomotopy (SmallEtaleQc X) (smallNisnevichTopology X))
      ((coordinates (SmallEtaleQc X)).op ⋙ P)) :
    let I := SmallEtaleQc X
    let Ψ := (equivNerveHo X).trans (coordinateEquivalence I)
    let j' := Ψ.functor.map j
    let p' := Ψ.functor.map p
    let q : pushout (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ⟶
        yoneda.obj (Ψ.functor.obj U) :=
      pushout.desc (yoneda.map j') (yoneda.map p') (by
        rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
    Function.Bijective (fun g : yoneda.obj (Ψ.functor.obj U) ⟶ P ↦ q ≫ g) := by
  intro I Ψ j' p' q
  have hΨ_eq : Ψ.functor = (equivNerveHo X).functor ⋙ coordinates I := by
    simp [Ψ, Equivalence.trans_functor, coordinateEquivalence_functor]
  have hH₀ : Presheaf.IsSheaf (nisnevichEtaleQcTopology X) (Ψ.functor.op ⋙ P) := by
    rw [hΨ_eq]
    exact isSheaf_comp_equivNerveHo ((coordinates I).op ⋙ P) hP
  have : Mono j := by
    have : IsOpenImmersion j.hom.left := hDist.openImmersion
    exact ⟨fun {Z} f₁ f₂ hf ↦ EtaleQc.hom_ext ((cancel_mono j.hom.left).1
      (congrArg (fun k : Z ⟶ U ↦ k.hom.left) hf))⟩
  have hLim := sectionConeIsLimit_of_sheaf j p (Ψ.functor.op ⋙ P) (nisnevichEtaleQcTopology X)
    hH₀ (ofTwoArrows_mem_nisnevichEtaleQcTopology X j p hDist)
    (separating_ofTwoArrows_mem_nisnevichEtaleQcTopology X j p hDist)
  let ePb : Ψ.functor.obj (pullback j p) ≅ pullback j' p' :=
    PreservesPullback.iso Ψ.functor j p
  have hePb_fst : ePb.hom ≫ pullback.fst j' p' = Ψ.functor.map (pullback.fst j p) :=
    PreservesPullback.iso_hom_fst Ψ.functor j p
  have hePb_snd : ePb.hom ≫ pullback.snd j' p' = Ψ.functor.map (pullback.snd j p) :=
    PreservesPullback.iso_hom_snd Ψ.functor j p
  rw [Function.bijective_iff_existsUnique]
  intro f
  let xW : P.obj (op (Ψ.functor.obj W)) :=
    yonedaEquiv (pushout.inl (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f)
  let xV : P.obj (op (Ψ.functor.obj V)) :=
    yonedaEquiv (pushout.inr (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f)
  have hMatch : P.map (Ψ.functor.map (pullback.fst j p)).op xW =
      P.map (Ψ.functor.map (pullback.snd j p)).op xV := by
    rw [← hePb_fst, ← hePb_snd, op_comp, op_comp, P.map_comp, P.map_comp]
    apply congrArg (P.map ePb.hom.op)
    have hL : P.map (pullback.fst j' p').op xW =
        CategoryTheory.yonedaEquiv (yoneda.map (pullback.fst j' p') ≫
          pushout.inl (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f) := by
      have hn := congrArg (fun φ : (Ψ.functor.obj W ⟶ Ψ.functor.obj W) ⟶
          P.obj (op (pullback j' p')) ↦ φ (𝟙 (Ψ.functor.obj W)))
        ((pushout.inl (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f).naturality
          (pullback.fst j' p').op)
      simpa [xW, CategoryTheory.yonedaEquiv_apply] using hn.symm
    have hR : P.map (pullback.snd j' p').op xV =
        CategoryTheory.yonedaEquiv (yoneda.map (pullback.snd j' p') ≫
          pushout.inr (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f) := by
      have hn := congrArg (fun φ : (Ψ.functor.obj V ⟶ Ψ.functor.obj V) ⟶
          P.obj (op (pullback j' p')) ↦ φ (𝟙 (Ψ.functor.obj V)))
        ((pushout.inr (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f).naturality
          (pullback.snd j' p').op)
      simpa [xV, CategoryTheory.yonedaEquiv_apply] using hn.symm
    exact hL.trans ((congrArg CategoryTheory.yonedaEquiv (by
      rw [← Category.assoc, ← Category.assoc, pushout.condition])).trans hR.symm)
  let c : PullbackCone ((Ψ.functor.op ⋙ P).map (pullback.fst j p).op)
      ((Ψ.functor.op ⋙ P).map (pullback.snd j p).op) :=
    PullbackCone.mk (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ xW)
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ xV)
      (by ext _; exact hMatch)
  let xU : P.obj (op (Ψ.functor.obj U)) := (hLim.lift c) PUnit.unit
  have hxW : P.map j'.op xU = xW :=
    congrArg (fun φ : PUnit.{u + 1} ⟶ P.obj (op (Ψ.functor.obj W)) ↦ φ PUnit.unit)
      (hLim.fac c (.some .left))
  have hxV : P.map p'.op xU = xV :=
    congrArg (fun φ : PUnit.{u + 1} ⟶ P.obj (op (Ψ.functor.obj V)) ↦ φ PUnit.unit)
      (hLim.fac c (.some .right))
  refine ⟨CategoryTheory.yonedaEquiv.symm xU, ?_, fun g hg ↦ ?_⟩
  · apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc]
      apply CategoryTheory.yonedaEquiv.injective
      change P.map (𝟙 _ ≫ j').op xU = xW
      rw [Category.id_comp]
      exact hxW
    · rw [← Category.assoc, pushout.inr_desc]
      apply CategoryTheory.yonedaEquiv.injective
      change P.map (𝟙 _ ≫ p').op xU = xV
      rw [Category.id_comp]
      exact hxV
  · apply CategoryTheory.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    let yG : P.obj (op (Ψ.functor.obj U)) := CategoryTheory.yonedaEquiv g
    let m : PUnit.{u + 1} ⟶ (Ψ.functor.op ⋙ P).obj (op U) := TypeCat.ofHom fun _ ↦ yG
    have hgj : P.map j'.op yG = xW := by
      have h1 : yoneda.map j' ≫ g =
          pushout.inl (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f := by
        have hq_inl : pushout.inl (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ q =
            yoneda.map j' := pushout.inl_desc _ _ _
        rw [← hq_inl, Category.assoc, hg]
      have h2 := congrArg CategoryTheory.yonedaEquiv h1
      have hnat := congrArg (fun φ : (Ψ.functor.obj U ⟶ Ψ.functor.obj U) ⟶
          P.obj (op (Ψ.functor.obj W)) ↦ φ (𝟙 (Ψ.functor.obj U))) (g.naturality j'.op)
      refine hnat.symm.trans ?_
      simpa [yG, xW, CategoryTheory.yonedaEquiv_apply] using h2
    have hgp : P.map p'.op yG = xV := by
      have h1 : yoneda.map p' ≫ g =
          pushout.inr (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ f := by
        have hq_inr : pushout.inr (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ≫ q =
            yoneda.map p' := pushout.inr_desc _ _ _
        rw [← hq_inr, Category.assoc, hg]
      have h2 := congrArg CategoryTheory.yonedaEquiv h1
      have hnat := congrArg (fun φ : (Ψ.functor.obj U ⟶ Ψ.functor.obj U) ⟶
          P.obj (op (Ψ.functor.obj V)) ↦ φ (𝟙 (Ψ.functor.obj U))) (g.naturality p'.op)
      refine hnat.symm.trans ?_
      simpa [yG, xV, CategoryTheory.yonedaEquiv_apply] using h2
    have huniq : m = hLim.lift c := hLim.uniq c m (fun s ↦ by
      cases s with
      | none =>
        apply ConcreteCategory.hom_ext; intro _
        show P.map (Ψ.functor.map (pullback.fst j p)).op (P.map j'.op yG) =
          P.map (Ψ.functor.map (pullback.fst j p)).op xW
        rw [hgj]
      | some s =>
        cases s with
        | left =>
          apply ConcreteCategory.hom_ext; intro _
          exact hgj
        | right =>
          apply ConcreteCategory.hom_ext; intro _
          exact hgp)
    exact congrArg (fun φ : PUnit.{u + 1} ⟶ (Ψ.functor.op ⋙ P).obj (op U) ↦ φ PUnit.unit) huniq

/-- Left-exact sheafification `L` inverts the pushout comparison arrow `discretePresheaf P₀ ⟶ j(U')`
for every Nisnevich distinguished square `(j, p)`, so every Nisnevich ∞-sheaf `F` is local for it. -/
theorem isLocal_pushoutComparison_of_mem_nisnevichSheaves {U W V : EtaleQc X}
    (j : W ⟶ U) (p : V ⟶ U) (hDist : IsNisnevichDistinguished j.hom.left p.hom.left)
    (F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    let I := SmallEtaleQc X
    let Ψ := (equivNerveHo X).trans (coordinateEquivalence I)
    let j' := Ψ.functor.map j
    let p' := Ψ.functor.map p
    let P₀ := pushout (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p'))
    let q : P₀ ⟶ yoneda.obj (Ψ.functor.obj U) :=
      pushout.desc (yoneda.map j') (yoneda.map p') (by
        rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
    let xU : (nerve I).HomotopyCategory := (equivNerveHo X).functor.obj U
    ∃ (w : (presheaves (nerve I)).Edge (discretePresheaf P₀)
        (printedYonedaVertex (HomotopyCategory.objEquiv xU)))
      (eU : (presheafπ₀ I).obj (HomotopyCategory.mk (printedYonedaVertex (HomotopyCategory.objEquiv xU))) ≅
        yoneda.obj (Ψ.functor.obj U)),
      (presheafπ₀ I).map (homMk w) =
        (presheafπ₀DiscretePresheafIso P₀).hom ≫ q ≫ eU.inv ∧
      IsEquivalenceEdge (representedEdge F.val (SSet.yonedaEquiv.symm w.edge)) := by
  intro I Ψ j' p' P₀ q xU
  let K := smallNisnevichTopology X
  let J := nisnevichInfinityTopology X
  let Jho := ordinaryTopologyOnHomotopy I K
  let yU := printedYonedaVertex (HomotopyCategory.objEquiv xU)
  have hTruncU : IsTruncatedObject 0 yU := isTruncatedObject_printedYonedaVertex_nerve I _
  have hTruncP : IsTruncatedObject 0 (discretePresheaf P₀) :=
    isTruncatedObject_discretePresheaf P₀
  have hxU_eq : (presheafπ₀ I).obj (HomotopyCategory.mk yU) = (representableComponents I).obj xU := by
    change (presheafπ₀ I).obj (HomotopyCategory.mk (printedYonedaVertex (HomotopyCategory.objEquiv xU))) =
      (representableComponents I).obj xU
    induction xU using HomotopyCategory.rec with
    | mk v => rfl
  have hΨU : ordinaryObj I xU = Ψ.functor.obj U := by
    simp [Ψ, Equivalence.trans_functor, coordinateEquivalence_functor, coordinates, xU]
  let eU : (presheafπ₀ I).obj (HomotopyCategory.mk yU) ≅ yoneda.obj (Ψ.functor.obj U) :=
    eqToIso hxU_eq ≪≫ coordinateIso I xU ≪≫ eqToIso (congrArg yoneda.obj hΨU)
  let q_π₀ : (presheafπ₀ I).obj (HomotopyCategory.mk (discretePresheaf P₀)) ⟶
      (presheafπ₀ I).obj (HomotopyCategory.mk yU) :=
    (presheafπ₀DiscretePresheafIso P₀).hom ≫ q ≫ eU.inv
  obtain ⟨w_hom, hw_hom⟩ := (bijective_presheafπ₀_map _ _ hTruncU).2 q_π₀
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom w_hom
  have hw_π₀ : (presheafπ₀ I).map (homMk w) = q_π₀ := by rw [hw]; exact hw_hom
  refine ⟨w, eU, hw_π₀, ?_⟩
  -- Use the left exact sheafification `L ⊣ (nisnevichSheaves X).ι`.
  have hTopos := isSheafTopos_nisnevichInfinityTopology X
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    hTopos.isInfinityTopos.connectivityAmbient.quasicategory
  obtain ⟨L, hAdj, hLex⟩ := hTopos.isGeometricMorphism_ι
  have hP_lim : ∀ (K₀ : SSet.{u + 1}), K₀.Finite →
      ∀ (d : K₀ ⟶ presheaves (nerve I)), ∃ c, IsInfinityLimit d c :=
    fun K₀ _ d ↦ presheaves_hasFiniteLimits (nerve I) K₀ d
  have hLP_trunc : IsTruncatedObject 0 (L.app (op ⦋0⦌) (discretePresheaf P₀)) :=
    hLex.isTruncatedObject_map hP_lim 0 hTruncP
  have hLU_trunc : IsTruncatedObject 0 (L.app (op ⦋0⦌) yU) :=
    hLex.isTruncatedObject_map hP_lim 0 hTruncU
  -- Show `homMk (w.map L)` is an isomorphism in `h(nisnevichSheaves X)` by testing against all
  -- `0`-truncated sheaves `Z ∈ nisnevichSheaves X`.
  have hBij_shv : ∀ Z : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌, IsTruncatedObject 0 Z →
      Function.Bijective (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) yU) ⟶ HomotopyCategory.mk Z ↦
        homMk (w.map L) ≫ g) := by
    intro Z hZ
    obtain ⟨adj⟩ := hAdj.nonempty_adjunction
    have hZ_amb : IsTruncatedObject 0 Z.val :=
      (internal_truncated_iff_ambient I Jho hTopos Z).1 hZ
    have hZ_loc : localProperty I Jho ⟨HomotopyCategory.mk Z.val, hZ_amb⟩ :=
      (SiteSheaves.mem_sheavesOnSite_iff J Z.val).1 Z.property
    have hZ_sheaf : Presheaf.IsSheaf Jho
        ((coordinates I).op ⋙ (presheafπ₀ I).obj (HomotopyCategory.mk Z.val)) :=
      (localProperty_iff_isSheaf I Jho ⟨HomotopyCategory.mk Z.val, hZ_amb⟩).1 hZ_loc
    have hBij_q := bijective_precomp_pushoutDesc_of_nisnevichSheaf j p hDist
      ((presheafπ₀ I).obj (HomotopyCategory.mk Z.val)) hZ_sheaf
    -- Step A: precomposition by `q_π₀` is bijective on morphisms to `(presheafπ₀ I).obj (.mk Z.val)`.
    have hBij_qπ : Function.Bijective (fun k : (presheafπ₀ I).obj (HomotopyCategory.mk yU) ⟶
        (presheafπ₀ I).obj (HomotopyCategory.mk Z.val) ↦ q_π₀ ≫ k) := by
      let e1 := (presheafπ₀DiscretePresheafIso P₀).homCongr
        (Iso.refl ((presheafπ₀ I).obj (HomotopyCategory.mk Z.val)))
      let e2 := eU.homCongr (Iso.refl ((presheafπ₀ I).obj (HomotopyCategory.mk Z.val)))
      have hfac : (fun k ↦ q_π₀ ≫ k) = e1.symm ∘ (fun g ↦ q ≫ g) ∘ e2 := by
        funext k
        simp [q_π₀, e1, e2, Iso.homCongr_apply, Category.assoc]
      rw [hfac]
      exact e1.symm.bijective.comp (hBij_q.comp e2.bijective)
    -- Step B: via `bijective_presheafπ₀_map`, precomposition by `homMk w` is bijective in `h P(nerve I)`.
    have hBij_w : Function.Bijective (fun f : HomotopyCategory.mk yU ⟶ HomotopyCategory.mk Z.val ↦
        homMk w ≫ f) := by
      have hcomp :
          (fun k : (presheafπ₀ I).obj (HomotopyCategory.mk yU) ⟶
              (presheafπ₀ I).obj (HomotopyCategory.mk Z.val) ↦ q_π₀ ≫ k) ∘
          (fun f : HomotopyCategory.mk yU ⟶ HomotopyCategory.mk Z.val ↦
              (presheafπ₀ I).map f) =
          (fun f : HomotopyCategory.mk (discretePresheaf P₀) ⟶ HomotopyCategory.mk Z.val ↦
              (presheafπ₀ I).map f) ∘
          (fun f : HomotopyCategory.mk yU ⟶ HomotopyCategory.mk Z.val ↦
              homMk w ≫ f) := by
        funext f
        simp [hw_π₀]
      have h1 := bijective_presheafπ₀_map yU Z.val hZ_amb
      have h2 := bijective_presheafπ₀_map (discretePresheaf P₀) Z.val hZ_amb
      exact (h2.of_comp_iff' _).1 (hcomp ▸ hBij_qπ.comp h1)
    -- Step C: transport along `adj.homEquiv` to `h(nisnevichSheaves X)`.
    have hNat : (adj.homEquiv (HomotopyCategory.mk (discretePresheaf P₀)) (HomotopyCategory.mk Z)) ∘
        (fun g ↦ homMk (w.map L) ≫ g) =
        (fun f ↦ homMk w ≫ f) ∘
          (adj.homEquiv (HomotopyCategory.mk yU) (HomotopyCategory.mk Z)) := by
      funext g
      change adj.homEquiv _ _ ((mapHomotopyCategory L).map (homMk w) ≫ g) = _
      exact adj.homEquiv_naturality_left (homMk w) g
    exact ((adj.homEquiv _ _).bijective.of_comp_iff' _).1
      (hNat ▸ hBij_w.comp (adj.homEquiv _ _).bijective)
  -- From `hBij_shv`, `homMk (w.map L)` is an isomorphism by Yoneda on `0`-truncated objects!
  obtain ⟨r, hr⟩ := (hBij_shv _ hLP_trunc).2 (𝟙 _)
  have hl : homMk (w.map L) ≫ (r ≫ homMk (w.map L)) = homMk (w.map L) ≫ 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hrl : r ≫ homMk (w.map L) = 𝟙 _ := (hBij_shv _ hLU_trunc).1 hl
  have hIsoLw : IsIso (homMk (w.map L)) := ⟨⟨r, hr, hrl⟩⟩
  have hMem : SSet.yonedaEquiv.symm w.edge ∈ invertedArrows L := by
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine isIso_homMk_of_edge_eq (w.map L) _ ?_ hIsoLw
    have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w.edge ≫ L) =
        L.app (op ⦋1⦌) w.edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact h1.symm
  have hLoc := isLocal_invertedArrows_rightAdjoint hAdj F
  have hPre := (isLocal_iff_nativePrecomposition (invertedArrows L) F.val).1 hLoc _ hMem
  exact (isIso_nativePrecomposition_iff_representedEdge F.val _).1 hPre

end Locality

/-! ### Section 4: Strictification to Nisnevich Kan sheaves -/

section Excision

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The equivalence `EtaleQc X ≌ SmallEtaleQc X` threading through `coordinates (SmallEtaleQc X)`
so that Yoneda-component identifications match `OrdinaryTruncatedPresheaves.coordinateNatIso`. -/
abbrev nisnevichStrictEquiv (X : Scheme.{u}) : EtaleQc X ≌ SmallEtaleQc X :=
  (equivNerveHo X).trans (coordinateEquivalence (SmallEtaleQc X))

/-- If an edge `e` between two cocones `q, r : K▷ ⟶ C` has all vertex edges sent to equivalences
under `representedBy z`, then `representedCocone z r` and `representedCocone z q` are homotopic. -/
private theorem areHomotopic_representedCocone_of_pointwise
    {K C : SSet.{u + 1}} [C.Quasicategory] (z : C _⦋0⦌)
    (q r : simplicialRightCone K ⟶ C)
    (e : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r))
    (he : ∀ v : (simplicialRightCone K) _⦋0⦌,
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm (functionSpaceEdgeValue e v).edge))) :
    AreHomotopic (representedCocone z r) (representedCocone z q) := by
  let qTest : simplicialLeftCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj K.op) ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj spaces.{u + 1} :=
    (printedYonedaLiftedConeIso K.op).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (oppositeCoconeDiagram (comparisonArrowFamily e)) ≫
      testArrow z
  let H : simplicialLeftCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj K.op) ⊗
      (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
    (β_ _ (Δ[1] : SSet.{u + 2})).hom ≫ MonoidalClosed.uncurry qTest
  have hH0 : SSet.ι₀ ≫ H = representedCocone z r := by
    have hEval := representedTestCone_eval z (comparisonArrowFamily e) (0 : Fin 2)
    rw [show (0 : Fin 2).rev = 1 from rfl, comparisonArrowFamily_endpoint_one] at hEval
    rw [← hEval]
    change SSet.ι₀ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry qTest =
      qTest ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u + 1}
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
  have hH1 : SSet.ι₁ ≫ H = representedCocone z q := by
    have hEval := representedTestCone_eval z (comparisonArrowFamily e) (1 : Fin 2)
    rw [show (1 : Fin 2).rev = 0 from rfl, comparisonArrowFamily_endpoint_zero] at hEval
    rw [← hEval]
    change SSet.ι₁ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry qTest =
      qTest ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u + 1}
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
  have hVert : ∀ a : (simplicialLeftCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj K.op)) _⦋0⦌,
      IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const a)
        (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H) := by
    intro a
    have hEdge : CartesianMonoidalCategory.lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H =
        edgeOfArrowVertex (qTest.app (op ⦋0⦌) a) := by
      have hh : edgeOfArrowVertex (qTest.app (op ⦋0⦌) a) =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫
            MonoidalClosed.uncurry qTest := by
        rw [← curry_uncurry qTest, uncurry_curry]
        exact curry_vertex (MonoidalClosed.uncurry qTest) a
      rw [hh]
      dsimp only [H]
      rw [← Category.assoc]
      congr 1
    rw [hEdge]
    let b₀ : (simplicialLeftCone K.op) _⦋0⦌ :=
      ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) a).down
    let v : (simplicialRightCone K) _⦋0⦌ :=
      SSet.opObjEquiv ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv.app (op ⦋0⦌) b₀)
    have hqVal : qTest.app (op ⦋0⦌) a =
        (testArrow z).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((comparisonArrowFamily e).app (op ⦋0⦌) v))) := by
      dsimp only [qTest, b₀, v]
      change (testArrow z).app (op ⦋0⦌) (ULift.up
        ((oppositeCoconeDiagram (comparisonArrowFamily e)).app (op ⦋0⦌) _)) = _
      congr 2
    rw [hqVal, testArrow_atPoint, comparisonArrowFamily_at]
    exact he v
  rw [← hH0, ← hH1]
  exact areHomotopic_of_pointwise_isEquivalenceEdge H hVert

/-- Helper: `discretePointEquiv` commutes with `eqToHom` along equal vertices. -/
private theorem discretePointEquiv_eqToHom {y₁ y₂ : spaces.{u} _⦋0⦌} {A : Type u}
    (hy : y₁ = y₂) (h₁ : y₁ = spaces.ofKan (discreteKan A))
    (h₂ : y₂ = spaces.ofKan (discreteKan A)) (z : π₀ (spaces.vertexEquiv y₁).obj) :
    discretePointEquiv h₂ (eqToHom (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj) hy) z) =
      discretePointEquiv h₁ z := by
  subst hy
  rfl

/-- Helper: evaluating `(presheafπ₀DiscretePresheafIso P).hom.app c` via `discretePointEquiv`. -/
private theorem presheafπ₀DiscretePresheafIso_hom_app {C : Type u} [SmallCategory C]
    (P : Cᵒᵖ ⥤ Type u) (c : Cᵒᵖ)
    (hv : ((diagramOf (discretePresheaf P)).app (op ⦋0⦌)
        ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))) =
      spaces.ofKan (discreteKan (P.obj c)))
    (y : ((presheafπ₀ C).obj (HomotopyCategory.mk (discretePresheaf P))).obj c) :
    (presheafπ₀DiscretePresheafIso P).hom.app c y = discretePointEquiv hv y := by
  let g := (indexIso C).inv ≫ diagramOf (discretePresheaf P)
  have hg : g = discreteSpacesDiagram (AsSmall.down ⋙ P) := by
    dsimp only [g, diagramOf]
    rw [discretePresheaf, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  have h1 : (presheafπ₀DiscretePresheafIso P).hom.app c y =
      discreteSpacesDiagramπ₀Equiv hg (AsSmall.up.obj c)
        (spacesπ₀.map (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk (nerveVertex (AsSmall.up.obj c))))
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (indexIso C).inv
            (diagramOf (discretePresheaf P)))).symm)) y) := by
    dsimp only [presheafπ₀DiscretePresheafIso, discreteDiagramIso]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      NatIso.ofComponents_hom_app, types_comp_apply, Iso.symm_hom, eqToIso.inv, eqToHom_app]
    rfl
  rw [h1]
  have hMap : spacesπ₀.map (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk (nerveVertex (AsSmall.up.obj c))))
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (indexIso C).inv
        (diagramOf (discretePresheaf P)))).symm)) y = y := by
    rw [eqToHom_map]
    simp
  rw [hMap]
  rfl

/-- Helper: `mapHomotopyCategory f` acts on `HomotopyCategory.mk x` as `HomotopyCategory.mk (f.app (op ⦋0⦌) x)`
without unfolding `f`. -/
private theorem mapHomotopyCategory_obj_mk_eq {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (mapHomotopyCategory f).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  rfl

/-- Helper: comparing `presheafπ₀DiscretePresheafIso` with `discreteSpacesDiagramπ₀Equiv`
on a generic square `g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve C)`. -/
private theorem presheafπ₀_eval_square_eq {C : Type u} [SmallCategory C]
    (g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve C))
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u))
    (hvert : ∀ s, g.app (op ⦋0⦌) (nerveVertex s) = discretePresheaf (H.obj s))
    (c : Cᵒᵖ)
    (hEv : g ≫ evalAtVertex ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))) spaces.{u} =
      discreteSpacesDiagram (H ⋙ (evaluation Cᵒᵖ (Type u)).obj c))
    (s : SquarePoset.{u + 1})
    (y : ((presheafπ₀ C).obj (HomotopyCategory.mk (g.app (op ⦋0⦌) (nerveVertex s)))).obj c) :
    ((eqToIso (congrArg (fun z ↦ (presheafπ₀ C).obj (HomotopyCategory.mk z)) (hvert s)) ≪≫
      presheafπ₀DiscretePresheafIso (H.obj s)).hom.app c) y =
    discreteSpacesDiagramπ₀Equiv hEv s
      (eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s))
          ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))).symm) y) := by
  have hGen : ∀ (z₁ : (printedPresheaves (nerve C)) _⦋0⦌) (hz : z₁ = discretePresheaf (H.obj s))
      (h₁ : ((evalAtVertex ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))) spaces.{u}).app (op ⦋0⦌) z₁) =
        spaces.ofKan (discreteKan ((H.obj s).obj c)))
      (w : ((presheafπ₀ C).obj (HomotopyCategory.mk z₁)).obj c),
      ((eqToIso (congrArg (fun z ↦ (presheafπ₀ C).obj (HomotopyCategory.mk z)) hz) ≪≫
        presheafπ₀DiscretePresheafIso (H.obj s)).hom.app c) w =
      discretePointEquiv h₁ (eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex z₁ ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))).symm) w) := by
    intro z₁ hz h₁ w
    subst hz
    have hv_hom : (indexIso C).hom.app (op ⦋0⦌)
        ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))) =
        nerveVertex (AsSmall.up.obj c) := by
      change ((indexIso C).inv ≫ (indexIso C).hom).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)) = _
      rw [Iso.inv_hom_id]; rfl
    have hV2 : ((diagramOf (discretePresheaf (H.obj s))).app (op ⦋0⦌)
        ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))) =
        spaces.ofKan (discreteKan ((H.obj s).obj c)) := by
      dsimp only [diagramOf]
      rw [discretePresheaf, Equiv.symm_apply_apply]
      change (discreteSpacesDiagram (AsSmall.down ⋙ H.obj s)).app (op ⦋0⦌)
        ((indexIso C).hom.app (op ⦋0⦌) ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))) = _
      rw [hv_hom]
      exact discreteSpacesDiagram_vertex (AsSmall.down ⋙ H.obj s) (AsSmall.up.obj c)
    simp only [eqToIso_refl, Iso.refl_trans]
    rw [presheafπ₀DiscretePresheafIso_hom_app (H.obj s) c hV2]
    exact (discretePointEquiv_eqToHom
      (eval_vertex (discretePresheaf (H.obj s))
        ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)))).symm hV2 h₁ w).symm
  exact hGen (g.app (op ⦋0⦌) (nerveVertex s)) (hvert s) _ y

/-- Helper: comparing `presheafπ₀` on an edge of a diagram `g` with `mapπ₀` on the evaluated edge. -/
private theorem presheafπ₀_map_edge_eval {C : Type u} [SmallCategory C]
    (g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve C))
    {s₁ s₂ : SquarePoset.{u + 1}} (α : s₁ ⟶ s₂) (c : Cᵒᵖ)
    (x : ((presheafπ₀ C).obj (HomotopyCategory.mk (g.app (op ⦋0⦌) (nerveVertex s₁)))).obj c) :
    let v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) _⦋0⦌ :=
      (indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))
    eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s₂)) v).symm)
      (((presheafπ₀ C).map ((mapHomotopyCategory g).map (homMk (nerve.edgeMk α)))).app c x) =
    mapπ₀ (spacesHom ((nerve.edgeMk α).map (g ≫ evalAtVertex v spaces.{u}))).hom
      (eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s₁)) v).symm) x) := by
  intro v
  have hVal : ((presheafπ₀ C).map ((mapHomotopyCategory g).map (homMk (nerve.edgeMk α)))).app c =
      spacesπ₀.map (valueHom ((mapHomotopyCategory g).map (homMk (nerve.edgeMk α))) v) := rfl
  rw [hVal, mapHomotopyCategory_map_homMk]
  have h2 : spacesπ₀.map (valueHom (homMk ((nerve.edgeMk α).map g)) v) =
      eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s₁)) v).symm) ≫
      spacesπ₀.map (homMk ((nerve.edgeMk α).map (g ≫ evalAtVertex v spaces.{u}))) ≫
      eqToHom (C := Type u) (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
        (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s₂)) v)) := by
    dsimp only [valueHom]
    rw [mapHomotopyCategory_map_homMk, spacesπ₀.map_comp, spacesπ₀.map_comp, eqToHom_map, eqToHom_map]
    rfl
  rw [h2]
  have hCancel : ∀ {A B : Type u} (h : A = B) (z : A),
      eqToHom (C := Type u) h.symm (eqToHom (C := Type u) h z) = z := fun h z ↦ by subst h; rfl
  exact (hCancel (congrArg (fun u ↦ π₀ (spaces.vertexEquiv u).obj)
    (eval_vertex (g.app (op ⦋0⦌) (nerveVertex s₂)) v)) _).trans
    (spacesπ₀_map_homMk ((nerve.edgeMk α).map (g ≫ evalAtVertex v spaces.{u})) _)

/-- Generic naturality of `presheafπ₀DiscretePresheafIso` along any square `g` in `printedPresheaves (nerve C)`
whose vertices and pointwise evaluations agree with `H`. -/
private def presheafπ₀DiscretePresheafSquareIsoOf {C : Type u} [SmallCategory C]
    (g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve C))
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u))
    (hVert : ∀ s, g.app (op ⦋0⦌) (nerveVertex s) = discretePresheaf (H.obj s))
    (hEvAll : ∀ c : Cᵒᵖ,
      g ≫ evalAtVertex ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))) spaces.{u} =
        discreteSpacesDiagram (H ⋙ (evaluation Cᵒᵖ (Type u)).obj c)) :
    (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory g) ⋙ presheafπ₀ C ≅ H := by
  have hObj (s : SquarePoset.{u + 1}) :
      ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory g) ⋙ presheafπ₀ C).obj s =
        (presheafπ₀ C).obj (HomotopyCategory.mk (g.app (op ⦋0⦌) (nerveVertex s))) :=
    congrArg (presheafπ₀ C).obj (mapHomotopyCategory_obj_mk_eq g (nerveVertex s))
  refine NatIso.ofComponents (fun s ↦
    eqToIso (hObj s) ≪≫
    eqToIso (congrArg (fun x ↦ (presheafπ₀ C).obj (HomotopyCategory.mk x)) (hVert s)) ≪≫
    presheafπ₀DiscretePresheafIso (H.obj s)) ?_
  intro s₁ s₂ α
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have hEv := hEvAll c
  have hStep := discreteSpacesDiagramπ₀Equiv_map hEv α
  have hEdgeNat := presheafπ₀_map_edge_eval g α c x
  have hL := presheafπ₀_eval_square_eq g H hVert c hEv s₂
    (((presheafπ₀ C).map ((mapHomotopyCategory g).map (homMk (nerve.edgeMk α)))).app c x)
  have hR := presheafπ₀_eval_square_eq g H hVert c hEv s₁ x
  change ((eqToIso (congrArg (fun z ↦ (presheafπ₀ C).obj (HomotopyCategory.mk z)) (hVert s₂)) ≪≫
      presheafπ₀DiscretePresheafIso (H.obj s₂)).hom.app c)
        ((eqToHom (hObj s₂)).app c
          (((presheafπ₀ C).map ((mapHomotopyCategory g).map (homMk (nerve.edgeMk α)))).app c x)) =
    (H.map α).app c
      (((eqToIso (congrArg (fun z ↦ (presheafπ₀ C).obj (HomotopyCategory.mk z)) (hVert s₁)) ≪≫
        presheafπ₀DiscretePresheafIso (H.obj s₁)).hom.app c) ((eqToHom (hObj s₁)).app c x))
  have hObj_rfl (s : SquarePoset.{u + 1}) (z) : (eqToHom (hObj s)).app c z = z := rfl
  rw [hObj_rfl, hObj_rfl, hL, hR, hEdgeNat]
  exact hStep _

/-- Naturality of `presheafπ₀DiscretePresheafIso` along a square `H` of presheaves of sets. -/
private def presheafπ₀DiscretePresheafSquareIso {C : Type u} [SmallCategory C]
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u)) :
    (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (squareIsoNerve.{u + 1}.inv ≫ discretePresheafSquare H)) ⋙
      presheafπ₀ C ≅ H :=
  presheafπ₀DiscretePresheafSquareIsoOf
    (squareIsoNerve.{u + 1}.inv ≫ discretePresheafSquare H) H
    (discretePresheafSquare_vertex H)
    (fun c ↦ by
      let v := (indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))
      have hv_hom : (indexIso C).hom.app (op ⦋0⦌) v = nerveVertex (AsSmall.up.obj c) := by
        change ((indexIso C).inv ≫ (indexIso C).hom).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c)) = _
        rw [Iso.inv_hom_id]; rfl
      have hv_obj : AsSmall.down.obj (((indexIso C).hom.app (op ⦋0⦌) v).obj 0) = c := by
        rw [hv_hom]; rfl
      rw [Category.assoc, discretePresheafSquare_eval, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
      exact congrArg (fun d ↦ discreteSpacesDiagram (H ⋙ (evaluation Cᵒᵖ (Type u)).obj d)) hv_obj)

/-- Component formula for `(presheafπ₀DiscretePresheafSquareIsoOf g H hVert hEvAll).hom.app s`. -/
private theorem presheafπ₀DiscretePresheafSquareIsoOf_hom_app {C : Type u} [SmallCategory C]
    (g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve C))
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u))
    (hVert : ∀ s, g.app (op ⦋0⦌) (nerveVertex s) = discretePresheaf (H.obj s))
    (hEvAll : ∀ c : Cᵒᵖ,
      g ≫ evalAtVertex ((indexIso C).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj c))) spaces.{u} =
        discreteSpacesDiagram (H ⋙ (evaluation Cᵒᵖ (Type u)).obj c))
    (s : SquarePoset.{u + 1}) :
    ∃ h : ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory g) ⋙ presheafπ₀ C).obj s =
        (presheafπ₀ C).obj (HomotopyCategory.mk (discretePresheaf (H.obj s))),
      (presheafπ₀DiscretePresheafSquareIsoOf g H hVert hEvAll).hom.app s =
        eqToHom h ≫ (presheafπ₀DiscretePresheafIso (H.obj s)).hom := by
  refine ⟨(congrArg (presheafπ₀ C).obj (mapHomotopyCategory_obj_mk_eq g (nerveVertex s))).trans
      (congrArg (fun x ↦ (presheafπ₀ C).obj (HomotopyCategory.mk x)) (hVert s)), ?_⟩
  dsimp only [presheafπ₀DiscretePresheafSquareIsoOf, NatIso.ofComponents_hom_app, Iso.trans_hom,
    eqToIso.hom]
  rw [← Category.assoc, eqToHom_trans]

/-- Component formula for `(presheafπ₀DiscretePresheafSquareIso H).hom.app s`. -/
private theorem presheafπ₀DiscretePresheafSquareIso_hom_app {C : Type u} [SmallCategory C]
    (H : SquarePoset.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u)) (s : SquarePoset.{u + 1}) :
    ∃ h : ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (squareIsoNerve.{u + 1}.inv ≫ discretePresheafSquare H)) ⋙
          presheafπ₀ C).obj s =
        (presheafπ₀ C).obj (HomotopyCategory.mk (discretePresheaf (H.obj s))),
      (presheafπ₀DiscretePresheafSquareIso H).hom.app s =
        eqToHom h ≫ (presheafπ₀DiscretePresheafIso (H.obj s)).hom :=
  presheafπ₀DiscretePresheafSquareIsoOf_hom_app _ H _ _ s

/-- Public copy of `StrictKanPullbacks.squarePosetDown`. -/
def squarePosetDownCat : SquarePoset.{u + 1} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down⟩
  map h := homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))

/-- Public copy of `StrictKanPullbacks.squareNerveLift`. -/
def squareNerveLiftCat :
    nerve SquarePoset.{u + 1} ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ squarePosetDownCat)
  naturality _ _ _ := rfl

/-- Generic compatibility of `squarePosetDownCat` with `commSquareDiagram` and a functor `F`. -/
private theorem squarePosetDownCat_comp_commSquareDiagram {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {P Q R S : A} (fst : P ⟶ Q) (snd : P ⟶ R) (f : Q ⟶ S) (g : R ⟶ S)
    (w : fst ≫ f = snd ≫ g) :
    squarePosetDownCat.{u} ⋙ commSquareDiagram.{u} (F.map fst) (F.map snd) (F.map f) (F.map g)
        (by rw [← F.map_comp, ← F.map_comp, w]) =
      commSquareDiagram.{u + 1} fst snd f g w ⋙ F := by
  let L := squarePosetDownCat.{u} ⋙
    commSquareDiagram.{u} (F.map fst) (F.map snd) (F.map f) (F.map g)
      (by rw [← F.map_comp, ← F.map_comp, w])
  let R := commSquareDiagram.{u + 1} fst snd f g w ⋙ F
  refine CategoryTheory.Functor.ext (fun s ↦ ?_) (fun {x y} m ↦ ?_)
  · obtain ⟨⟨a, c⟩⟩ := s; fin_cases a <;> fin_cases c <;> rfl
  · by_cases hEq : x = y
    · subst hEq; obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    · obtain ⟨⟨p₁, q₁⟩⟩ := x; obtain ⟨⟨p₂, q₂⟩⟩ := y
      have hle : (p₁, q₁) ≤ (p₂, q₂) := ULift.up_le.1 (leOfHom m)
      have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hEq (by rw [h])
      have hcases :
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 0)) ∨
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (0, 1)) ∨
          ((p₁, q₁) = (1, 0) ∧ (p₂, q₂) = (1, 1)) ∨
          ((p₁, q₁) = (0, 1) ∧ (p₂, q₂) = (1, 1)) ∨
          ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 1)) := by
        revert hle hne; decide +revert
      rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · cases Prod.mk.inj h1' with | intro x1 x2 =>
          subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
            subst y1 y2
            change L.map m = eqToHom rfl ≫ R.map m ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            dsimp only [L, R, Functor.comp_map]
            rw [commSquareDiagram_map₁, commSquareDiagram_map₁]
      · cases Prod.mk.inj h1' with | intro x1 x2 =>
          subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
            subst y1 y2
            change L.map m = eqToHom rfl ≫ R.map m ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            dsimp only [L, R, Functor.comp_map]
            rw [commSquareDiagram_map₂, commSquareDiagram_map₂]
      · cases Prod.mk.inj h1' with | intro x1 x2 =>
          subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
            subst y1 y2
            change L.map m = eqToHom rfl ≫ R.map m ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            dsimp only [L, R, Functor.comp_map]
            rw [commSquareDiagram_map₃, commSquareDiagram_map₃]
      · cases Prod.mk.inj h1' with | intro x1 x2 =>
          subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
            subst y1 y2
            change L.map m = eqToHom rfl ≫ R.map m ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            dsimp only [L, R, Functor.comp_map]
            rw [commSquareDiagram_map₄, commSquareDiagram_map₄]
      · cases Prod.mk.inj h1' with | intro x1 x2 =>
          subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
            subst y1 y2
            let e₁ : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
            let e₂ : (⟨(1, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
            obtain rfl : m = e₁ ≫ e₂ := Subsingleton.elim _ _
            change L.map (e₁ ≫ e₂) = eqToHom rfl ≫ R.map (e₁ ≫ e₂) ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id, L.map_comp, R.map_comp]
            dsimp only [L, R, Functor.comp_map]
            rw [commSquareDiagram_map₁, commSquareDiagram_map₃, commSquareDiagram_map₁,
              commSquareDiagram_map₃]

/-- Helper: two edges with the same underlying `1`-simplex give the same morphism in the homotopy
category up to `eqToHom`. -/
private theorem homMk_eq_of_edge_eq_eqToHom {C : SSet.{u}} {x₁ y₁ x₂ y₂ : C _⦋0⦌}
    {e₁ : Edge x₁ y₁} {e₂ : Edge x₂ y₂} (he : e₁.edge = e₂.edge)
    (hx : HomotopyCategory.mk x₁ = HomotopyCategory.mk x₂)
    (hy : HomotopyCategory.mk y₁ = HomotopyCategory.mk y₂) :
    homMk e₁ = eqToHom hx ≫ homMk e₂ ≫ eqToHom hy.symm := by
  have hx' : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have hy' : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  subst hx' hy'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext he)

/-- Helper: `nerveAdjunction.unit.app S` sends a `1`-simplex `s` to `ComposableArrows.mk₁ (homMk (Edge.mk' s))`. -/
private theorem nerveAdjunction_unit_edge_eq {S : SSet.{u}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (homMk (Edge.mk' s)) := by
  have hSub : ∀ a b : (Δ[1] : SSet.{u}).HomotopyCategory, Subsingleton (a ⟶ b) := by
    refine fun a b ↦ ⟨fun f g ↦ ?_⟩
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
    congr 1; apply Edge.ext; refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    match j with
    | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
    | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app (op ⦋1⦌) ι = s := SSet.yonedaEquiv_symm_app_id s
  have hObj (u : (Δ[1] : SSet.{u}) _⦋1⦌) (i : Fin 2) :
      ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) u).obj i =
        HomotopyCategory.mk ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u) := by
    have hnat := (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).naturality_apply
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u
    exact (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat).symm.trans
      (nerveAdjunction_unit_vertex ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u))
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι =
      ComposableArrows.mk₁ (homMk (Edge.mk' ι)) := by
    refine ComposableArrows.ext₁ ?_ ?_ ((hSub _ _).elim _ _)
    · refine (hObj ι 0).trans ?_
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) from by
        ext i; fin_cases i; rfl]
      rfl
    · refine (hObj ι 1).trans ?_
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) from by
        ext i; fin_cases i; rfl]
      rfl
  have hNat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app (op ⦋1⦌) ι) =
      (nerveMap (mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι) :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ nerve S.HomotopyCategory ↦ φ.app (op ⦋1⦌) ι)
      (nerveAdjunction.unit.naturality p)
  rw [← hp, hNat, hΔ]
  change (ComposableArrows.mk₁ (homMk (Edge.mk' ι))) ⋙ mapHomotopyCategory p =
    ComposableArrows.mk₁ (homMk (Edge.mk' (p.app (op ⦋1⦌) ι)))
  refine ComposableArrows.ext₁
    (mapHomotopyCategory_obj_mk_eq p _ |>.trans (congrArg HomotopyCategory.mk
      (NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op ι)))
    (mapHomotopyCategory_obj_mk_eq p _ |>.trans (congrArg HomotopyCategory.mk
      (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op ι))) ?_
  change (mapHomotopyCategory p).map (homMk (Edge.mk' ι)) = _
  rw [mapHomotopyCategory_map_homMk]
  exact homMk_eq_of_edge_eq_eqToHom (e₁ := (Edge.mk' ι).map p)
    (e₂ := Edge.mk' (p.app (op ⦋1⦌) ι)) rfl
    (congrArg HomotopyCategory.mk (NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op ι))
    (congrArg HomotopyCategory.mk (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op ι))

/-- Canonical isomorphism `toNerveHomotopyCategory I ≅ (nerveOrdinaryEquivalence I).inverse`. -/
private def toNerveHomotopyCategoryIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ≅ (nerveOrdinaryEquivalence I).inverse := by
  let ε := (nerveOrdinaryEquivalence I).functor
  have hTri : nerveAdjunction.unit.app (nerve I) ≫ nerveMap ε = 𝟙 (nerve I) :=
    nerveAdjunction.right_triangle_components (Cat.of I)
  have hObj (a : I) : (toNerveHomotopyCategory I ⋙ ε).obj a = (𝟭 I).obj a := by
    have h := congrArg (fun F : nerve I ⟶ nerve I ↦ (F.app (op ⦋0⦌) (nerveVertex a)).obj 0) hTri
    have hu : ((nerveAdjunction.unit.app (nerve I)).app (op ⦋0⦌) (nerveVertex a)).obj 0 =
        HomotopyCategory.mk (nerveVertex a) :=
      nerveAdjunction_unit_vertex (C := nerve I) (nerveVertex a)
    change ε.obj (((nerveAdjunction.unit.app (nerve I)).app (op ⦋0⦌) (nerveVertex a)).obj 0) = a at h
    rw [hu] at h
    exact h
  have hComp : toNerveHomotopyCategory I ⋙ ε = 𝟭 I := by
    refine CategoryTheory.Functor.ext hObj (fun {a b} f ↦ ?_)
    have h := congrArg (fun F : nerve I ⟶ nerve I ↦ F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hTri
    have hu := nerveAdjunction_unit_edge_eq (S := nerve I) (ComposableArrows.mk₁ f)
    have h1 : (ComposableArrows.mk₁ (homMk (Edge.mk' (ComposableArrows.mk₁ f))) ⋙ ε) =
        ComposableArrows.mk₁ f := by
      change ((nerveAdjunction.unit.app (nerve I)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ⋙ ε = _ at h
      rw [hu] at h
      exact h
    have h2 : ε.map (homMk (Edge.mk' (ComposableArrows.mk₁ f))) =
        eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) h1) ≫ f ≫
        eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 1) h1).symm := by
      have key : ∀ {c₁ c₂ : ComposableArrows I 1} (hc : c₁ = c₂),
          c₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) hc) ≫
            c₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
            eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 1) hc).symm := by
        intro c₁ c₂ hc; subst hc; simp
      exact key h1
    have hEdge : homMk (nerve.edgeMk f) =
        eqToHom (congrArg HomotopyCategory.mk (nerve.edgeMk f).src_eq.symm) ≫
        homMk (Edge.mk' (ComposableArrows.mk₁ f)) ≫
        eqToHom (congrArg HomotopyCategory.mk (nerve.edgeMk f).tgt_eq.symm).symm :=
      homMk_eq_of_edge_eq_eqToHom (e₁ := nerve.edgeMk f) (e₂ := Edge.mk' (ComposableArrows.mk₁ f))
        rfl (congrArg HomotopyCategory.mk (nerve.edgeMk f).src_eq.symm)
        (congrArg HomotopyCategory.mk (nerve.edgeMk f).tgt_eq.symm)
    change ε.map (homMk (nerve.edgeMk f)) = eqToHom (hObj a) ≫ f ≫ eqToHom (hObj b).symm
    rw [hEdge, ε.map_comp, ε.map_comp, h2]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact Functor.isoWhiskerLeft (toNerveHomotopyCategory I) (nerveOrdinaryEquivalence I).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hComp) (nerveOrdinaryEquivalence I).inverse ≪≫
    Functor.leftUnitor _

/-- Generic homotopy-category identification of `squareNerveLiftCat ≫ UL.map (nerveMap sq)`. -/
private theorem toNerveHomotopyCategory_squareNerveLiftCat {I : Type u} [SmallCategory I]
    (sq : SquarePoset.{u} ⥤ I) :
    toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) =
    squarePosetDownCat.{u} ⋙ sq ⋙ toNerveHomotopyCategory I ⋙
      homotopyCategoryULiftUp.{u + 1} (nerve I) := by
  let g := squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)
  have hObj (s : SquarePoset.{u + 1}) :
      (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory g).obj s =
      (squarePosetDownCat.{u} ⋙ sq ⋙ toNerveHomotopyCategory I ⋙
        homotopyCategoryULiftUp.{u + 1} (nerve I)).obj s := by
    refine (mapHomotopyCategory_obj_mk_eq g (nerveVertex s)).trans ?_
    apply congrArg HomotopyCategory.mk
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext hObj (fun {s₁ s₂} hij ↦ ?_)
  change (mapHomotopyCategory g).map (homMk (nerve.edgeMk hij)) =
    eqToHom (hObj s₁) ≫ (homotopyCategoryULiftUp.{u + 1} (nerve I)).map
      (homMk (nerve.edgeMk (sq.map (squarePosetDownCat.map hij)))) ≫ eqToHom (hObj s₂).symm
  rw [mapHomotopyCategory_map_homMk, homotopyCategoryULiftUp_map]
  have hEdgeEq : ((nerve.edgeMk hij).map g).edge =
      (edgeULiftUp.{u + 1} (nerve.edgeMk (sq.map (squarePosetDownCat.map hij)))).edge := by
    apply ULift.ext
    exact ComposableArrows.ext₁ rfl rfl (by
      change sq.map (squarePosetDownCat.map hij) =
        eqToHom rfl ≫ sq.map (squarePosetDownCat.map hij) ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])
  exact homMk_eq_of_edge_eq_eqToHom hEdgeEq (hObj s₁) (hObj s₂)

/-- Generic homotopy-category identification of `squareNerveLiftCat ≫ UL.map (nerveMap sq) ≫ j`
composed with `presheafπ₀ I`. -/
private theorem toNerveHomotopyCategory_squareNerveLiftCat_yoneda
    {E : Type*} [Category E] {I : Type u} [SmallCategory I]
    (eS : E ⥤ I) (sqE : SquarePoset.{u + 1} ⥤ E) (sq : SquarePoset.{u} ⥤ I)
    (hSqDownEq : squarePosetDownCat.{u} ⋙ sq = sqE ⋙ eS) :
    toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq) ≫
        printedYonedaEmbedding (nerve I)) ⋙ presheafπ₀ I =
    sqE ⋙ eS ⋙ toNerveHomotopyCategory I ⋙ representableComponents I := by
  have hComp : mapHomotopyCategory ((squareNerveLiftCat ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) ≫ printedYonedaEmbedding (nerve I)) =
      mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) ⋙
        mapHomotopyCategory (printedYonedaEmbedding (nerve I)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [← Category.assoc squareNerveLiftCat, hComp]
  have hL : toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) =
      (sqE ⋙ eS) ⋙ (toNerveHomotopyCategory I ⋙ homotopyCategoryULiftUp.{u + 1} (nerve I)) := by
    rw [toNerveHomotopyCategory_squareNerveLiftCat sq, ← Functor.assoc, hSqDownEq]
  calc toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        (mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) ⋙
          mapHomotopyCategory (printedYonedaEmbedding (nerve I))) ⋙ presheafπ₀ I
      = (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq))) ⋙
          (mapHomotopyCategory (printedYonedaEmbedding (nerve I)) ⋙ presheafπ₀ I) := rfl
    _ = ((sqE ⋙ eS) ⋙ (toNerveHomotopyCategory I ⋙ homotopyCategoryULiftUp.{u + 1} (nerve I))) ⋙
          (mapHomotopyCategory (printedYonedaEmbedding (nerve I)) ⋙ presheafπ₀ I) := by rw [hL]
    _ = sqE ⋙ eS ⋙ toNerveHomotopyCategory I ⋙ representableComponents I := rfl

/-- Pure categorical helper for conjugating a naturality square by `F.map (eqToHom _)`. -/
private theorem conjugate_nat_square_map {𝒞 : Type (u + 1)} {𝒟 : Type (u + 1)}
    [Category.{u + 1} 𝒞] [Category.{u} 𝒟] (F : 𝒞 ⥤ 𝒟)
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : 𝒞}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    (fq : a₁ ⟶ b₁) (fr : c₁ ⟶ d₁) (βx : F.obj a₂ ⟶ F.obj c₂) (βy : F.obj b₂ ⟶ F.obj d₂)
    (hNat : F.map (eqToHom ha.symm ≫ fq ≫ eqToHom hb) ≫ βy =
            βx ≫ F.map (eqToHom hc.symm ≫ fr ≫ eqToHom hd)) :
    F.map fq ≫ F.map (eqToHom hb) ≫ βy ≫ F.map (eqToHom hd.symm) =
    (F.map (eqToHom ha) ≫ βx ≫ F.map (eqToHom hc.symm)) ≫ F.map fr := by
  subst ha hb hc hd
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, F.map_id] using hNat

/-- Helper: evaluating `(toNerveHomotopyCategory ⋙ mapHomotopyCategory (ιSq.inv ≫ r) ⋙ presheafπ₀ I).obj s`
at `v = ιSq.inv.app (op ⦋0⦌) (nerveVertex s)` without unfolding `r`. -/
private theorem presheafπ₀_obj_comp_app_eq {K : SSet.{u + 1}} {I : Type u} [SmallCategory I]
    (ιSq : K ≅ nerve SquarePoset.{u + 1}) (r : K ⟶ printedPresheaves (nerve I))
    (s : SquarePoset.{u + 1}) (v : K _⦋0⦌) (hv : ιSq.inv.app (op ⦋0⦌) (nerveVertex s) = v) :
    (presheafπ₀ I).obj (HomotopyCategory.mk (r.app (op ⦋0⦌) v)) =
      ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        mapHomotopyCategory (ιSq.inv ≫ r)) ⋙ presheafπ₀ I).obj s := by
  subst hv; rfl

/-- Helper: identifying `HomotopyCategory.mk (q.app (op ⦋0⦌) v)` with the object of
`toNerveHomotopyCategory ⋙ mapHomotopyCategory (ιSq.inv ≫ q)` without unfolding `q`. -/
private theorem mk_eq_mapHomotopyCategory_inv {K : SSet.{u + 1}} {I : Type u} [SmallCategory I]
    (ιSq : K ≅ nerve SquarePoset.{u + 1}) (q : K ⟶ printedPresheaves (nerve I)) (v : K _⦋0⦌) :
    HomotopyCategory.mk (q.app (op ⦋0⦌) v) =
      (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory (ιSq.inv ≫ q)).obj
        ((ιSq.hom.app (op ⦋0⦌) v).obj 0) := by
  have h1 : nerveVertex ((ιSq.hom.app (op ⦋0⦌) v).obj 0) = ιSq.hom.app (op ⦋0⦌) v :=
    ComposableArrows.ext₀ rfl
  have hv : (ιSq.inv ≫ q).app (op ⦋0⦌) (nerveVertex ((ιSq.hom.app (op ⦋0⦌) v).obj 0)) =
      q.app (op ⦋0⦌) v := by
    change q.app (op ⦋0⦌) (ιSq.inv.app (op ⦋0⦌) (nerveVertex ((ιSq.hom.app (op ⦋0⦌) v).obj 0))) = _
    rw [h1]
    change q.app (op ⦋0⦌) ((ιSq.hom ≫ ιSq.inv).app (op ⦋0⦌) v) = _
    rw [Iso.hom_inv_id]; rfl
  exact (congrArg HomotopyCategory.mk hv.symm).trans
    (mapHomotopyCategory_obj_mk_eq (ιSq.inv ≫ q) (nerveVertex ((ιSq.hom.app (op ⦋0⦌) v).obj 0))).symm

/-- Generic helper: given an isomorphism `ιSq : K ≅ nerve SquarePoset.{u + 1}`, two diagrams
`q, r : K ⟶ presheaves (nerve I)` with `r` pointwise `0`-truncated, and a natural transformation
`β` between their induced functors `SquarePoset ⥤ (Iᵒᵖ ⥤ Type u)`, lift `β` to an edge `e : q ⟶ r`
in `ihom K (presheaves (nerve I))`. -/
private theorem exists_edge_of_presheafπ₀_square_natTrans {K : SSet.{u + 1}}
    {I : Type u} [SmallCategory I]
    (ιSq : K ≅ nerve SquarePoset.{u + 1})
    (q r : K ⟶ printedPresheaves (nerve I))
    (htr : ∀ v : K _⦋0⦌, IsTruncatedObject 0 (r.app (op ⦋0⦌) v))
    (β : ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
            mapHomotopyCategory (ιSq.inv ≫ q)) ⋙ presheafπ₀ I) ⟶
          ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
            mapHomotopyCategory (ιSq.inv ≫ r)) ⋙ presheafπ₀ I)) :
    ∃ (e : Edge (functionSpaceVertexEquiv K (printedPresheaves (nerve I)) q)
        (functionSpaceVertexEquiv K (printedPresheaves (nerve I)) r)),
      (∀ v : K _⦋0⦌,
        (presheafπ₀ I).map (homMk (functionSpaceEdgeValue e v)) =
          (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v)) ≫
          β.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) ≫
          (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm)) ∧
      (∀ v : K _⦋0⦌, IsTruncatedObject 0 (q.app (op ⦋0⦌) v) →
        IsIso (β.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0)) →
        IsIso (homMk (functionSpaceEdgeValue e v))) := by
  have hLift : ∀ v : K _⦋0⦌,
      ∃! φ : HomotopyCategory.mk (q.app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) v),
        (presheafπ₀ I).map φ =
          (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v)) ≫
          β.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) ≫
          (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm) :=
    fun v ↦ (bijective_presheafπ₀_map (q.app (op ⦋0⦌) v) (r.app (op ⦋0⦌) v) (htr v)).existsUnique _
  let φ_v (v : K _⦋0⦌) :
      HomotopyCategory.mk (q.app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) v) :=
    (hLift v).choose
  have hφ_v (v : K _⦋0⦌) := (hLift v).choose_spec.1
  have hφ_nat : ∀ {x y : K _⦋0⦌} (f : Edge x y),
      homMk (f.map q) ≫ φ_v y = φ_v x ≫ homMk (f.map r) := by
    intro x y f
    apply (bijective_presheafπ₀_map _ _ (htr y)).1
    dsimp only
    rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_comp, hφ_v x, hφ_v y]
    let sx : SquarePoset.{u + 1} := (ιSq.hom.app (op ⦋0⦌) x).obj 0
    let sy : SquarePoset.{u + 1} := (ιSq.hom.app (op ⦋0⦌) y).obj 0
    have hsx : nerveVertex sx = ιSq.hom.app (op ⦋0⦌) x := ComposableArrows.ext₀ rfl
    have hsy : nerveVertex sy = ιSq.hom.app (op ⦋0⦌) y := ComposableArrows.ext₀ rfl
    let fx' : Edge (nerveVertex sx) (nerveVertex sy) := (f.map ιSq.hom).ofEq hsx.symm hsy.symm
    obtain ⟨m, hm⟩ := nerve.edgeMk_surjective fx'
    have hEdgeQ : ((nerve.edgeMk m).map (ιSq.inv ≫ q)).edge = (f.map q).edge := by
      rw [hm]
      change (ιSq.hom ≫ ιSq.inv ≫ q).app (op ⦋1⦌) f.edge = q.app (op ⦋1⦌) f.edge
      rw [Iso.hom_inv_id_assoc]
    have hEdgeR : ((nerve.edgeMk m).map (ιSq.inv ≫ r)).edge = (f.map r).edge := by
      rw [hm]
      change (ιSq.hom ≫ ιSq.inv ≫ r).app (op ⦋1⦌) f.edge = r.app (op ⦋1⦌) f.edge
      rw [Iso.hom_inv_id_assoc]
    have hq_edge : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (ιSq.inv ≫ q)).map m =
        eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q x).symm ≫
        homMk (f.map q) ≫
        eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q y) := by
      change (mapHomotopyCategory (ιSq.inv ≫ q)).map (homMk (nerve.edgeMk m)) = _
      rw [mapHomotopyCategory_map_homMk]
      exact homMk_eq_of_edge_eq_eqToHom hEdgeQ
        (mk_eq_mapHomotopyCategory_inv ιSq q x).symm
        (mk_eq_mapHomotopyCategory_inv ιSq q y).symm
    have hr_edge : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (ιSq.inv ≫ r)).map m =
        eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r x).symm ≫
        homMk (f.map r) ≫
        eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r y) := by
      change (mapHomotopyCategory (ιSq.inv ≫ r)).map (homMk (nerve.edgeMk m)) = _
      rw [mapHomotopyCategory_map_homMk]
      exact homMk_eq_of_edge_eq_eqToHom hEdgeR
        (mk_eq_mapHomotopyCategory_inv ιSq r x).symm
        (mk_eq_mapHomotopyCategory_inv ιSq r y).symm
    have hNat : (presheafπ₀ I).map ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (ιSq.inv ≫ q)).map m) ≫ β.app sy =
        β.app sx ≫ (presheafπ₀ I).map ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
          mapHomotopyCategory (ιSq.inv ≫ r)).map m) := β.naturality m
    rw [hq_edge, hr_edge] at hNat
    exact conjugate_nat_square_map (presheafπ₀ I)
      (mk_eq_mapHomotopyCategory_inv ιSq q x)
      (mk_eq_mapHomotopyCategory_inv ιSq q y)
      (mk_eq_mapHomotopyCategory_inv ιSq r x)
      (mk_eq_mapHomotopyCategory_inv ιSq r y)
      (homMk (f.map q)) (homMk (f.map r)) (β.app sx) (β.app sy) hNat
  obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural q r htr φ_v (fun _ _ f ↦ hφ_nat f)
  refine ⟨e, fun v ↦ by rw [he v]; exact hφ_v v, fun v hqv hB ↦ ?_⟩
  have hIsoβ : IsIso ((presheafπ₀ I).map (homMk (functionSpaceEdgeValue e v))) := by
    rw [he v, hφ_v v]
    have hE1 : IsIso ((presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v))) :=
      Functor.map_isIso (presheafπ₀ I) (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v))
    have hE2 : IsIso ((presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm)) :=
      Functor.map_isIso (presheafπ₀ I) (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm)
    exact IsIso.comp_isIso' hE1 (IsIso.comp_isIso' hB hE2)
  obtain ⟨ψ, hψ⟩ := (bijective_presheafπ₀_map _ _ hqv).2
    (inv ((presheafπ₀ I).map (homMk (functionSpaceEdgeValue e v))))
  dsimp only at hψ
  exact ⟨⟨ψ, (bijective_presheafπ₀_map _ _ hqv).1 (by
      dsimp only
      rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_id, hψ, IsIso.hom_inv_id]),
    (bijective_presheafπ₀_map _ _ (htr v)).1 (by
      dsimp only
      rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_id, hψ, IsIso.inv_hom_id])⟩⟩

/-- Natural transformation from the pushout square of representables to the representable square
associated to a pullback square in a category `I`. -/
private def pushoutSquareToRepresentables {E : Type*} [Category E] {I : Type u} [SmallCategory I]
    (Φ : E ⥤ I) {P W V U : E} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U) (p : V ⟶ U)
    (w : fst ≫ j = snd ≫ p) [HasPullback (Φ.map j) (Φ.map p)]
    (hPbMap : IsPullback (Φ.map fst) (Φ.map snd) (Φ.map j) (Φ.map p)) :
    let j' := Φ.map j
    let p' := Φ.map p
    let H : SquarePoset.{u + 1} ⥤ (Iᵒᵖ ⥤ Type u) :=
      commSquareDiagram.{u + 1} (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p'))
        (pushout.inl _ _) (pushout.inr _ _) pushout.condition
    let sqE : SquarePoset.{u + 1} ⥤ E := commSquareDiagram.{u + 1} fst snd j p w
    H ⟶ sqE ⋙ Φ ⋙ yoneda := by
  intro j' p' H sqE
  let ePb : Φ.obj P ≅ pullback j' p' := hPbMap.isoPullback
  let q_desc : pushout (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p')) ⟶
      yoneda.obj (Φ.obj U) :=
    pushout.desc (yoneda.map j') (yoneda.map p') (by
      rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have hFst : ePb.inv ≫ Φ.map fst = pullback.fst j' p' := by
    rw [Iso.inv_comp_eq]; exact hPbMap.isoPullback_hom_fst.symm
  have hSnd : ePb.inv ≫ Φ.map snd = pullback.snd j' p' := by
    rw [Iso.inv_comp_eq]; exact hPbMap.isoPullback_hom_snd.symm
  exact
    { app := fun s ↦ by
        obtain ⟨⟨a, c⟩⟩ := s
        match a, c with
        | 0, 0 => exact yoneda.map ePb.inv
        | 1, 0 => exact 𝟙 _
        | 0, 1 => exact 𝟙 _
        | 1, 1 => exact q_desc
      naturality := fun s₁ s₂ hij ↦ by
        by_cases hEq : s₁ = s₂
        · subst hEq; obtain rfl : hij = 𝟙 _ := Subsingleton.elim _ _; simp
        · obtain ⟨⟨p₁, q₁⟩⟩ := s₁; obtain ⟨⟨p₂, q₂⟩⟩ := s₂
          have hle : (p₁, q₁) ≤ (p₂, q₂) := ULift.up_le.1 (leOfHom hij)
          have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hEq (by rw [h])
          have hcases :
              ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 0)) ∨
              ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (0, 1)) ∨
              ((p₁, q₁) = (1, 0) ∧ (p₂, q₂) = (1, 1)) ∨
              ((p₁, q₁) = (0, 1) ∧ (p₂, q₂) = (1, 1)) ∨
              ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 1)) := by
            revert hle hne; decide +revert
          rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · cases Prod.mk.inj h1' with | intro a b =>
              subst a b; cases Prod.mk.inj h2' with | intro c d =>
                subst c d
                change (H.map hij) ≫ 𝟙 _ = yoneda.map ePb.inv ≫ yoneda.map (Φ.map (sqE.map hij))
                rw [Category.comp_id, ← yoneda.map_comp]
                simp [H, sqE, commSquareDiagram_map₁, hFst]
          · cases Prod.mk.inj h1' with | intro a b =>
              subst a b; cases Prod.mk.inj h2' with | intro c d =>
                subst c d
                change (H.map hij) ≫ 𝟙 _ = yoneda.map ePb.inv ≫ yoneda.map (Φ.map (sqE.map hij))
                rw [Category.comp_id, ← yoneda.map_comp]
                simp [H, sqE, commSquareDiagram_map₂, hSnd]
          · cases Prod.mk.inj h1' with | intro a b =>
              subst a b; cases Prod.mk.inj h2' with | intro c d =>
                subst c d
                change (H.map hij) ≫ q_desc = 𝟙 _ ≫ yoneda.map (Φ.map (sqE.map hij))
                simp [H, sqE, q_desc, j', commSquareDiagram_map₃]
          · cases Prod.mk.inj h1' with | intro a b =>
              subst a b; cases Prod.mk.inj h2' with | intro c d =>
                subst c d
                change (H.map hij) ≫ q_desc = 𝟙 _ ≫ yoneda.map (Φ.map (sqE.map hij))
                simp [H, sqE, q_desc, p', commSquareDiagram_map₄]
          · cases Prod.mk.inj h1' with | intro a b =>
              subst a b; cases Prod.mk.inj h2' with | intro c d =>
                subst c d
                let e₁ : (⟨(0, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
                let e₂ : (⟨(1, 0)⟩ : SquarePoset.{u + 1}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
                obtain rfl : hij = e₁ ≫ e₂ := Subsingleton.elim _ _
                change H.map (e₁ ≫ e₂) ≫ q_desc =
                  yoneda.map ePb.inv ≫ yoneda.map (Φ.map (sqE.map (e₁ ≫ e₂)))
                rw [H.map_comp, sqE.map_comp, Φ.map_comp, yoneda.map_comp,
                  ← yoneda.map_comp_assoc, Category.assoc]
                simp [H, sqE, q_desc, j', commSquareDiagram_map₁, commSquareDiagram_map₃, hFst] }

private theorem pushoutSquareToRepresentables_isIso_00 {E : Type*} [Category E] {I : Type u}
    [SmallCategory I] (Φ : E ⥤ I) {P W V U : E} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U)
    (p : V ⟶ U) (w : fst ≫ j = snd ≫ p) [HasPullback (Φ.map j) (Φ.map p)]
    (hPbMap : IsPullback (Φ.map fst) (Φ.map snd) (Φ.map j) (Φ.map p)) :
    IsIso ((pushoutSquareToRepresentables Φ fst snd j p w hPbMap).app ⟨(0, 0)⟩) :=
  inferInstanceAs (IsIso (yoneda.map hPbMap.isoPullback.inv))

private theorem pushoutSquareToRepresentables_isIso_10 {E : Type*} [Category E] {I : Type u}
    [SmallCategory I] (Φ : E ⥤ I) {P W V U : E} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U)
    (p : V ⟶ U) (w : fst ≫ j = snd ≫ p) [HasPullback (Φ.map j) (Φ.map p)]
    (hPbMap : IsPullback (Φ.map fst) (Φ.map snd) (Φ.map j) (Φ.map p)) :
    IsIso ((pushoutSquareToRepresentables Φ fst snd j p w hPbMap).app ⟨(1, 0)⟩) :=
  inferInstanceAs (IsIso (𝟙 _))

private theorem pushoutSquareToRepresentables_isIso_01 {E : Type*} [Category E] {I : Type u}
    [SmallCategory I] (Φ : E ⥤ I) {P W V U : E} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U)
    (p : V ⟶ U) (w : fst ≫ j = snd ≫ p) [HasPullback (Φ.map j) (Φ.map p)]
    (hPbMap : IsPullback (Φ.map fst) (Φ.map snd) (Φ.map j) (Φ.map p)) :
    IsIso ((pushoutSquareToRepresentables Φ fst snd j p w hPbMap).app ⟨(0, 1)⟩) :=
  inferInstanceAs (IsIso (𝟙 _))

private theorem pushoutSquareToRepresentables_app_11 {E : Type*} [Category E] {I : Type u}
    [SmallCategory I] (Φ : E ⥤ I) {P W V U : E} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U)
    (p : V ⟶ U) (w : fst ≫ j = snd ≫ p) [HasPullback (Φ.map j) (Φ.map p)]
    (hPbMap : IsPullback (Φ.map fst) (Φ.map snd) (Φ.map j) (Φ.map p)) :
    (pushoutSquareToRepresentables Φ fst snd j p w hPbMap).app ⟨(1, 1)⟩ =
      pushout.desc (yoneda.map (Φ.map j)) (yoneda.map (Φ.map p)) (by
        rw [← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]) :=
  rfl

/-- Helper: an edge whose homotopy-category class is an isomorphism gives an equivalence `1`-simplex. -/
private theorem isEquivalenceEdge_of_isIso_homMk {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) (h : IsIso (homMk e)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
  unfold IsEquivalenceEdge
  exact isIso_homMk_of_edge_eq e _ (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).symm h

/-- Standalone lemma: computing the `s`-component of `isoQ` via `subst` on `g = squareIsoNerve.inv ≫ discretePresheafSquare H`. -/
private theorem presheafπ₀_isoQ_hom_app {I : Type u} [SmallCategory I]
    (g : nerve SquarePoset.{u + 1} ⟶ printedPresheaves (nerve I))
    (H : SquarePoset.{u + 1} ⥤ (Iᵒᵖ ⥤ Type u))
    (hg : g = squareIsoNerve.{u + 1}.inv ≫ discretePresheafSquare H)
    (s : SquarePoset.{u + 1}) :
    let isoQ : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        mapHomotopyCategory g) ⋙ presheafπ₀ I ≅ H :=
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft (toNerveHomotopyCategory SquarePoset.{u + 1})
          (eqToIso (congrArg mapHomotopyCategory hg))) (presheafπ₀ I) ≪≫
      presheafπ₀DiscretePresheafSquareIso H
    ∃ h : ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        mapHomotopyCategory g) ⋙ presheafπ₀ I).obj s =
        (presheafπ₀ I).obj (HomotopyCategory.mk (discretePresheaf (H.obj s))),
      isoQ.hom.app s = eqToHom h ≫ (presheafπ₀DiscretePresheafIso (H.obj s)).hom := by
  subst hg
  intro isoQ
  obtain ⟨hP, hP_eq⟩ := presheafπ₀DiscretePresheafSquareIso_hom_app H s
  refine ⟨hP, ?_⟩
  dsimp only [isoQ, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  change (presheafπ₀ I).map (𝟙 _) ≫ (presheafπ₀DiscretePresheafSquareIso H).hom.app s = _
  rw [(presheafπ₀ I).map_id, Category.id_comp, hP_eq]

/-- Zero-unification `eqToHom_map` for `presheafπ₀ I` on `printedPresheaves (nerve I)`. -/
private theorem presheafπ₀_map_eqToHom {I : Type u} [SmallCategory I]
    {x y : (printedPresheaves (nerve I)).HomotopyCategory} (h : x = y) :
    (presheafπ₀ I).map (eqToHom h) = eqToHom (congrArg (presheafπ₀ I).obj h) := by
  subst h
  change (presheafπ₀ I).map (𝟙 _) = 𝟙 _
  exact (presheafπ₀ I).map_id _

/-- Pure categorical 6-factor reassociation helper. -/
private theorem comp_six_assoc {𝒞 : Type*} [Category* 𝒞] {a b c d e f g h c' d' : 𝒞}
    (p₁ : a ⟶ b) (q₁ : b ⟶ c) (m₁ : c ⟶ d) (r₁ : d ⟶ e) (s₁ : e ⟶ f) (t₁ : f ⟶ g)
    (p' : a ⟶ h) (q' : h ⟶ c') (e₁ : c' ⟶ c) (e₂ : d ⟶ d') (m' : c' ⟶ d') (u₁ : d' ⟶ g)
    (h1 : p₁ ≫ q₁ = p' ≫ q' ≫ e₁) (h2 : r₁ ≫ s₁ ≫ t₁ = e₂ ≫ u₁) (h3 : e₁ ≫ m₁ ≫ e₂ = m') :
    (p₁ ≫ (q₁ ≫ m₁ ≫ r₁) ≫ s₁) ≫ t₁ = p' ≫ q' ≫ m' ≫ u₁ := by
  calc (p₁ ≫ (q₁ ≫ m₁ ≫ r₁) ≫ s₁) ≫ t₁
      = (p₁ ≫ q₁) ≫ m₁ ≫ (r₁ ≫ s₁ ≫ t₁) := by simp only [Category.assoc]
    _ = (p' ≫ q' ≫ e₁) ≫ m₁ ≫ (e₂ ≫ u₁) := by rw [h1, h2]
    _ = p' ≫ q' ≫ (e₁ ≫ m₁ ≫ e₂) ≫ u₁ := by simp only [Category.assoc]
    _ = p' ≫ q' ≫ m' ≫ u₁ := by rw [h3]

set_option maxHeartbeats 400000 in
/-- Generic vertex-`(1, 1)` arrow-isomorphism transfer for `isLimitDiagram_sitePresheafCone_of_mem_nisnevichSheaves`. -/
private theorem isEquivalenceEdge_representedEdge_vert11 {I : Type u} [SmallCategory I]
    {K : SSet.{u + 1}} (ιSq : K ≅ nerve SquarePoset.{u + 1})
    (q r : K ⟶ printedPresheaves (nerve I))
    (H R_fun : SquarePoset.{u + 1} ⥤ (Iᵒᵖ ⥤ Type u))
    (isoQ : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (ιSq.inv ≫ q)) ⋙ presheafπ₀ I ≅ H)
    (isoR : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
      mapHomotopyCategory (ιSq.inv ≫ r)) ⋙ presheafπ₀ I ≅ R_fun)
    (α : H ⟶ R_fun)
    (e : Edge (functionSpaceVertexEquiv K (printedPresheaves (nerve I)) q)
      (functionSpaceVertexEquiv K (printedPresheaves (nerve I)) r))
    (v : K _⦋0⦌) (hs' : (ιSq.hom.app (op ⦋0⦌) v).obj 0 = ⟨(1, 1)⟩)
    (hqv : q.app (op ⦋0⦌) v = discretePresheaf (H.obj ⟨(1, 1)⟩))
    (hQ_app : ∃ h : ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        mapHomotopyCategory (ιSq.inv ≫ q)) ⋙ presheafπ₀ I).obj ⟨(1, 1)⟩ =
        (presheafπ₀ I).obj (HomotopyCategory.mk (discretePresheaf (H.obj ⟨(1, 1)⟩))),
      isoQ.hom.app ⟨(1, 1)⟩ = eqToHom h ≫ (presheafπ₀DiscretePresheafIso (H.obj ⟨(1, 1)⟩)).hom)
    (y₀ : (printedPresheaves (nerve I)) _⦋0⦌)
    (htr_rv : IsTruncatedObject 0 (r.app (op ⦋0⦌) v))
    (htr_y₀ : IsTruncatedObject 0 y₀)
    (eU : (presheafπ₀ I).obj (HomotopyCategory.mk y₀) ≅ R_fun.obj ⟨(1, 1)⟩)
    (w : Edge (discretePresheaf (H.obj ⟨(1, 1)⟩)) y₀)
    (hw_π₀ : (presheafπ₀ I).map (homMk w) =
      (presheafπ₀DiscretePresheafIso (H.obj ⟨(1, 1)⟩)).hom ≫ α.app ⟨(1, 1)⟩ ≫ eU.inv)
    (he_π₀ : (presheafπ₀ I).map (homMk (functionSpaceEdgeValue e v)) =
      (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v)) ≫
      (isoQ.hom ≫ α ≫ isoR.inv).app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) ≫
      (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm))
    (F_val : (printedPresheaves (nerve I)) _⦋0⦌)
    (hw_loc : IsEquivalenceEdge (representedEdge F_val (SSet.yonedaEquiv.symm w.edge))) :
    IsEquivalenceEdge (representedEdge F_val (SSet.yonedaEquiv.symm (functionSpaceEdgeValue e v).edge)) := by
  have hv11 : ιSq.inv.app (op ⦋0⦌) (nerveVertex (⟨(1, 1)⟩ : SquarePoset.{u + 1})) = v := by
    have h2 : nerveVertex (⟨(1, 1)⟩ : SquarePoset.{u + 1}) = ιSq.hom.app (op ⦋0⦌) v :=
      ComposableArrows.ext₀ hs'.symm
    rw [h2]; change (ιSq.hom ≫ ιSq.inv).app (op ⦋0⦌) v = v; rw [Iso.hom_inv_id]; rfl
  let i_iso : HomotopyCategory.mk (q.app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk (discretePresheaf (H.obj ⟨(1, 1)⟩)) :=
    eqToIso (congrArg HomotopyCategory.mk hqv)
  have hFr11 : (presheafπ₀ I).obj (HomotopyCategory.mk (r.app (op ⦋0⦌) v)) =
      ((toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
        mapHomotopyCategory (ιSq.inv ≫ r)) ⋙ presheafπ₀ I).obj ⟨(1, 1)⟩ :=
    presheafπ₀_obj_comp_app_eq ιSq r ⟨(1, 1)⟩ v hv11
  let eR_pi : (presheafπ₀ I).obj (HomotopyCategory.mk (r.app (op ⦋0⦌) v)) ≅
      (presheafπ₀ I).obj (HomotopyCategory.mk y₀) :=
    eqToIso hFr11 ≪≫ isoR.app ⟨(1, 1)⟩ ≪≫ eU.symm
  obtain ⟨j_hom, hj_hom⟩ := (bijective_presheafπ₀_map _ _ htr_y₀).2 eR_pi.hom
  obtain ⟨j_inv, hj_inv⟩ := (bijective_presheafπ₀_map _ _ htr_rv).2 eR_pi.inv
  dsimp only at hj_hom hj_inv
  let j_iso : HomotopyCategory.mk (r.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk y₀ :=
    { hom := j_hom
      inv := j_inv
      hom_inv_id := (bijective_presheafπ₀_map _ _ htr_rv).1 (by
        dsimp only; rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_id, hj_hom, hj_inv, eR_pi.hom_inv_id])
      inv_hom_id := (bijective_presheafπ₀_map _ _ htr_y₀).1 (by
        dsimp only; rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_id, hj_inv, hj_hom, eR_pi.inv_hom_id]) }
  have hComm : homMk (functionSpaceEdgeValue e v) ≫ j_iso.hom = i_iso.hom ≫ homMk w := by
    apply (bijective_presheafπ₀_map _ _ htr_y₀).1
    dsimp only
    rw [(presheafπ₀ I).map_comp, (presheafπ₀ I).map_comp, he_π₀, hw_π₀]
    have hIsoQ11 : (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq q v)) ≫
        isoQ.hom.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) =
        (presheafπ₀ I).map i_iso.hom ≫ (presheafπ₀DiscretePresheafIso (H.obj ⟨(1, 1)⟩)).hom ≫
          eqToHom (congrArg H.obj hs'.symm) := by
      have key : ∀ (s' : SquarePoset.{u + 1}) (hs₁ : s' = ⟨(1, 1)⟩)
          (hEq : HomotopyCategory.mk (q.app (op ⦋0⦌) v) =
            (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory (ιSq.inv ≫ q)).obj s'),
          (presheafπ₀ I).map (eqToHom hEq) ≫ isoQ.hom.app s' =
          (presheafπ₀ I).map i_iso.hom ≫ (presheafπ₀DiscretePresheafIso (H.obj ⟨(1, 1)⟩)).hom ≫
            eqToHom (congrArg H.obj hs₁.symm) := by
        intro s' hs₁ hEq; subst hs₁
        obtain ⟨hQ_obj, hQ_eq⟩ := hQ_app
        rw [hQ_eq, ← Category.assoc, presheafπ₀_map_eqToHom, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
        dsimp only [i_iso, eqToIso.hom]
        rw [presheafπ₀_map_eqToHom]
      exact key _ hs' _
    have hIsoR11 : isoR.inv.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) ≫
        (presheafπ₀ I).map (eqToHom (mk_eq_mapHomotopyCategory_inv ιSq r v).symm) ≫
        (presheafπ₀ I).map j_iso.hom =
        eqToHom (congrArg R_fun.obj hs') ≫ eU.inv := by
      have key : ∀ (s' : SquarePoset.{u + 1}) (hs₁ : s' = ⟨(1, 1)⟩)
          (hEq : (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙ mapHomotopyCategory (ιSq.inv ≫ r)).obj s' =
            HomotopyCategory.mk (r.app (op ⦋0⦌) v)),
          isoR.inv.app s' ≫ (presheafπ₀ I).map (eqToHom hEq) ≫ (presheafπ₀ I).map j_iso.hom =
          eqToHom (congrArg R_fun.obj hs₁) ≫ eU.inv := by
        intro s' hs₁ hEq; subst hs₁
        dsimp only [j_iso]
        rw [hj_hom, eqToHom_refl, Category.id_comp]
        have hCanc : (presheafπ₀ I).map (eqToHom hEq) ≫ eqToHom hFr11 = 𝟙 _ := by
          rw [presheafπ₀_map_eqToHom, eqToHom_trans, eqToHom_refl]
        dsimp only [eR_pi, Iso.trans_hom, eqToIso.hom, Iso.symm_hom]
        rw [← Category.assoc ((presheafπ₀ I).map (eqToHom hEq)), hCanc, Category.id_comp,
          ← Category.assoc (isoR.inv.app ⟨(1, 1)⟩)]
        change (isoR.inv.app ⟨(1, 1)⟩ ≫ isoR.hom.app ⟨(1, 1)⟩) ≫ eU.inv = eU.inv
        rw [Iso.inv_hom_id_app, Category.id_comp]
      exact key _ hs' _
    have hAlpha11 : eqToHom (congrArg H.obj hs'.symm) ≫
        α.app ((ιSq.hom.app (op ⦋0⦌) v).obj 0) ≫
        eqToHom (congrArg R_fun.obj hs') = α.app ⟨(1, 1)⟩ := by
      have key : ∀ (s' : SquarePoset.{u + 1}) (hs₁ : s' = ⟨(1, 1)⟩),
          eqToHom (congrArg H.obj hs₁.symm) ≫ α.app s' ≫
          eqToHom (congrArg R_fun.obj hs₁) = α.app ⟨(1, 1)⟩ := by
        intro s' hs₁; subst hs₁
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact key _ hs'
    dsimp only [NatTrans.comp_app]
    exact comp_six_assoc _ _ _ _ _ _ _ _ _ _ _ _ hIsoQ11 hIsoR11 hAlpha11
  exact (representedEdge_iff_of_arrowIso F_val i_iso j_iso hComm).2 hw_loc

set_option maxHeartbeats 400000 in
/-- For a Nisnevich distinguished square `(j, p)` and any Nisnevich ∞-sheaf `F`, the site
evaluation of `F` on the image of the distinguished square under `(equivSmallEtaleQc X).functor`
is a limit cone in `spaces`. -/
theorem isLimitDiagram_sitePresheafCone_of_mem_nisnevichSheaves {U W V : EtaleQc X}
    (j : W ⟶ U) (p : V ⟶ U) (hDist : IsNisnevichDistinguished j.hom.left p.hom.left)
    (F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    let I := SmallEtaleQc X
    let eS := (equivSmallEtaleQc X).functor
    let sq : SquarePoset.{u} ⥤ I :=
      commSquareDiagram.{u} (eS.map (EtaleQc.pbFst j p)) (eS.map (EtaleQc.pbSnd j p))
        (eS.map j) (eS.map p)
        (by rw [← eS.map_comp, ← eS.map_comp, EtaleQc.pb_condition j p])
    let b : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
      horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
        squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)
    IsLimitDiagram (sitePresheafCone F.val b) := by
  intro I eS sq b
  let Ψ := nisnevichStrictEquiv X
  let j' := Ψ.functor.map j
  let p' := Ψ.functor.map p
  have : Mono j := by
    have : IsOpenImmersion j.hom.left := hDist.openImmersion
    exact ⟨fun {Z} f₁ f₂ hf ↦ EtaleQc.hom_ext ((cancel_mono j.hom.left).1
      (congrArg (fun k : Z ⟶ U ↦ k.hom.left) hf))⟩
  have : Mono j' := Ψ.functor.map_mono j
  have : Mono (pullback.snd j' p') := pullback.snd_of_mono
  -- Build the pushout square `q` of discrete presheaves and the representable square `r`.
  let H : SquarePoset.{u + 1} ⥤ (Iᵒᵖ ⥤ Type u) :=
    commSquareDiagram.{u + 1} (yoneda.map (pullback.fst j' p')) (yoneda.map (pullback.snd j' p'))
      (pushout.inl _ _) (pushout.inr _ _) pushout.condition
  let q : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶ printedPresheaves (nerve I) :=
    horn20RightConeIsoSquare.{u + 1}.hom ≫ discretePresheafSquare H
  let r : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶ printedPresheaves (nerve I) :=
    b ≫ printedYonedaEmbedding (nerve I)
  have hq : IsColimitDiagram q :=
    isColimitDiagram_discretePresheaf_pushout (pullback.fst j' p') (pullback.snd j' p')
  have htr : ∀ v : (simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1})) _⦋0⦌,
      IsTruncatedObject 0 (r.app (op ⦋0⦌) v) := by
    intro v
    change IsTruncatedObject 0 ((printedYonedaEmbedding (nerve I)).app (op ⦋0⦌) (b.app (op ⦋0⦌) v))
    have hb : b.app (op ⦋0⦌) v = ULift.up (b.app (op ⦋0⦌) v).down := rfl
    rw [hb]
    exact isTruncatedObject_printedYonedaVertex_nerve I _
  -- Get the local pushout comparison arrow `w` from Section 3.
  obtain ⟨w, eU, hw_π₀, hw_loc⟩ := isLocal_pushoutComparison_of_mem_nisnevichSheaves j p hDist F
  -- Compare `q` and `r` on the square poset `SquarePoset.{u + 1}` via `presheafπ₀ I`.
  let ιSq : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ≅ nerve SquarePoset.{u + 1} :=
    horn20RightConeIsoSquare.{u + 1} ≪≫ squareIsoNerve.{u + 1}
  let sqE : SquarePoset.{u + 1} ⥤ EtaleQc X :=
    commSquareDiagram.{u + 1} (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p
      (EtaleQc.pb_condition j p)
  have hPb : IsPullback (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p :=
    IsPullback.of_isLimit (EtaleQc.pbIsLimit j p)
  let hPbMap := hPb.map Ψ.functor
  -- Natural transformation `α : H ⟶ sqE ⋙ Ψ.functor ⋙ yoneda`.
  let α : H ⟶ sqE ⋙ Ψ.functor ⋙ yoneda :=
    pushoutSquareToRepresentables Ψ.functor (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p
      (EtaleQc.pb_condition j p) hPbMap
  -- Identify `F_q ≅ H` and `F_r ≅ sqE ⋙ Ψ.functor ⋙ yoneda`.
  let F_q := (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
    mapHomotopyCategory (ιSq.inv ≫ q)) ⋙ presheafπ₀ I
  let F_r := (toNerveHomotopyCategory SquarePoset.{u + 1} ⋙
    mapHomotopyCategory (ιSq.inv ≫ r)) ⋙ presheafπ₀ I
  have hιq : ιSq.inv ≫ q = squareIsoNerve.{u + 1}.inv ≫ discretePresheafSquare H := by
    dsimp only [ιSq, q]
    rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  let isoQ : F_q ≅ H :=
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (toNerveHomotopyCategory SquarePoset.{u + 1})
        (eqToIso (congrArg mapHomotopyCategory hιq))) (presheafπ₀ I) ≪≫
    presheafπ₀DiscretePresheafSquareIso H
  have hιr : ιSq.inv ≫ r = squareNerveLiftCat ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq) ≫ printedYonedaEmbedding (nerve I) := by
    dsimp only [ιSq, r, b]
    rw [Iso.trans_inv, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Category.assoc]
  have hSqDownEq : squarePosetDownCat ⋙ sq = sqE ⋙ eS :=
    squarePosetDownCat_comp_commSquareDiagram eS (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p
      (EtaleQc.pb_condition j p)
  have hFr_eq : F_r = sqE ⋙ eS ⋙ toNerveHomotopyCategory I ⋙ representableComponents I := by
    dsimp only [F_r]
    rw [Functor.assoc, hιr]
    exact toNerveHomotopyCategory_squareNerveLiftCat_yoneda eS sqE sq hSqDownEq
  have hCoord : Ψ.functor = (equivNerveHo X).functor ⋙ coordinates I := by
    dsimp only [Ψ, Equivalence.trans_functor]
    rw [coordinateEquivalence_functor]
  let isoR : F_r ≅ sqE ⋙ Ψ.functor ⋙ yoneda :=
    eqToIso hFr_eq ≪≫
    Functor.isoWhiskerLeft (sqE ⋙ eS)
      (Functor.isoWhiskerRight (toNerveHomotopyCategoryIso I) (representableComponents I)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (sqE ⋙ (equivNerveHo X).functor) (coordinateNatIso I) ≪≫
    eqToIso (by rw [hCoord]; rfl)
  -- Lift `isoQ.hom ≫ α ≫ isoR.inv : F_q ⟶ F_r` to an actual edge `e : q ⟶ r` in the function space.
  let β : F_q ⟶ F_r := isoQ.hom ≫ α ≫ isoR.inv
  obtain ⟨e, he_π₀, he_iso⟩ := exists_edge_of_presheafπ₀_square_natTrans ιSq q r htr β
  -- Show `representedEdge F.val` is an equivalence at every vertex `v` of `(Λ²₀)▷`.
  have hVert : ∀ v : (simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1})) _⦋0⦌,
      IsEquivalenceEdge (representedEdge (F.val : (printedPresheaves (nerve I)) _⦋0⦌)
        (SSet.yonedaEquiv.symm (functionSpaceEdgeValue e v).edge)) := by
    intro v
    have hq_trunc : IsTruncatedObject 0 (q.app (op ⦋0⦌) v) := by
      let s0 : SquarePoset.{u + 1} := (ιSq.hom.app (op ⦋0⦌) v).obj 0
      have hv : q.app (op ⦋0⦌) v = discretePresheaf (H.obj s0) := by
        have h1 : ιSq.inv.app (op ⦋0⦌) (nerveVertex s0) = v := by
          have h2 : nerveVertex s0 = ιSq.hom.app (op ⦋0⦌) v := ComposableArrows.ext₀ rfl
          rw [h2]; change (ιSq.hom ≫ ιSq.inv).app (op ⦋0⦌) v = v; rw [Iso.hom_inv_id]; rfl
        rw [← h1]
        change (ιSq.inv ≫ q).app (op ⦋0⦌) (nerveVertex s0) = _
        rw [hιq]
        exact discretePresheafSquare_vertex H s0
      rw [hv]
      exact isTruncatedObject_discretePresheaf _
    have he_iso_v := he_iso v hq_trunc
    generalize hs_def : (ιSq.hom.app (op ⦋0⦌) v).obj 0 = s at he_iso_v
    have hVert_of_iso (hA : IsIso (α.app s)) :
        IsEquivalenceEdge (representedEdge (F.val : (printedPresheaves (nerve I)) _⦋0⦌)
          (SSet.yonedaEquiv.symm (functionSpaceEdgeValue e v).edge)) := by
      have hB : IsIso (β.app s) :=
        IsIso.comp_isIso' (isoQ.app s).isIso_hom
          (IsIso.comp_isIso' hA (isoR.app s).isIso_inv)
      exact representedEdge_of_equivalence (F.val : (printedPresheaves (nerve I)) _⦋0⦌)
        (isEquivalenceEdge_of_isIso_homMk (functionSpaceEdgeValue e v) (he_iso_v hB))
    have hcases : s = ⟨(0, 0)⟩ ∨ s = ⟨(0, 1)⟩ ∨ s = ⟨(1, 0)⟩ ∨ s = ⟨(1, 1)⟩ := by
      obtain ⟨⟨a, c⟩⟩ := s; fin_cases a <;> fin_cases c <;> simp
    rcases hcases with hs | hs | hs | hs
    · exact hVert_of_iso (hs ▸ pushoutSquareToRepresentables_isIso_00 Ψ.functor
        (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p (EtaleQc.pb_condition j p) hPbMap)
    · exact hVert_of_iso (hs ▸ pushoutSquareToRepresentables_isIso_01 Ψ.functor
        (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p (EtaleQc.pb_condition j p) hPbMap)
    · exact hVert_of_iso (hs ▸ pushoutSquareToRepresentables_isIso_10 Ψ.functor
        (EtaleQc.pbFst j p) (EtaleQc.pbSnd j p) j p (EtaleQc.pb_condition j p) hPbMap)
    · -- `s = ⟨(1, 1)⟩`: `functionSpaceEdgeValue e v` is isomorphic to `w` in the arrow category!
      have hs' : (ιSq.hom.app (op ⦋0⦌) v).obj 0 = ⟨(1, 1)⟩ := hs_def.trans hs
      have hv11 : ιSq.inv.app (op ⦋0⦌) (nerveVertex (⟨(1, 1)⟩ : SquarePoset.{u + 1})) = v := by
        have h2 : nerveVertex (⟨(1, 1)⟩ : SquarePoset.{u + 1}) = ιSq.hom.app (op ⦋0⦌) v :=
          ComposableArrows.ext₀ hs'.symm
        rw [h2]; change (ιSq.hom ≫ ιSq.inv).app (op ⦋0⦌) v = v; rw [Iso.hom_inv_id]; rfl
      have hqv : q.app (op ⦋0⦌) v = discretePresheaf (H.obj ⟨(1, 1)⟩) := by
        rw [← hv11]
        change (ιSq.inv ≫ q).app (op ⦋0⦌) (nerveVertex ⟨(1, 1)⟩) = _
        rw [hιq]
        exact discretePresheafSquare_vertex H ⟨(1, 1)⟩
      exact isEquivalenceEdge_representedEdge_vert11 ιSq q r H (sqE ⋙ Ψ.functor ⋙ yoneda)
        isoQ isoR α e v hs' hqv (presheafπ₀_isoQ_hom_app (ιSq.inv ≫ q) H hιq ⟨(1, 1)⟩)
        (printedYonedaVertex (HomotopyCategory.objEquiv ((equivNerveHo X).functor.obj U)))
        (htr v) (isTruncatedObject_printedYonedaVertex_nerve I _) eU w hw_π₀ (he_π₀ v)
        (F.val : (printedPresheaves (nerve I)) _⦋0⦌) hw_loc
  -- Conclude `IsLimitDiagram (representedCocone F.val r)` and transfer to `sitePresheafCone F.val b`!
  have hLimR : IsLimitDiagram (representedCocone (F.val : (printedPresheaves (nerve I)) _⦋0⦌) r) :=
    (isLimitDiagram_iff_of_areHomotopic
      (areHomotopic_representedCocone_of_pointwise (F.val : (printedPresheaves (nerve I)) _⦋0⦌)
        q r e hVert)).2
      (isLimitDiagram_representedCocone (F.val : (printedPresheaves (nerve I)) _⦋0⦌) hq)
  exact (isLimitDiagram_representedYonedaSiteCone_iff F.val b).1 hLimR

/-- Helper: transporting `IsWeaklyContractible` across an isomorphism in `spaces.HomotopyCategory`. -/
private theorem isWeaklyContractible_of_spaces_iso {x y : spaces.{u} _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : IsWeaklyContractible (spaces.vertexEquiv x).obj) :
    IsWeaklyContractible (spaces.vertexEquiv y).obj := by
  obtain ⟨B₀, rfl⟩ : ∃ B₀ : KanCat.{u}, x = spaces.ofKan B₀ :=
    ⟨spaces.vertexEquiv x, (spaces.ofKan_vertexEquiv x).symm⟩
  obtain ⟨A₀, rfl⟩ : ∃ A₀ : KanCat.{u}, y = spaces.ofKan A₀ :=
    ⟨spaces.vertexEquiv y, (spaces.ofKan_vertexEquiv y).symm⟩
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.inv
  have hIso : IsIso (homMk f) := by rw [hf]; infer_instance
  let φ : A₀ ⟶ B₀ := spacesHom f
  have hInv : HasSimplicialHomotopyInverse φ.hom := by
    refine hasSimplicialHomotopyInverse_of_isIso_homMk φ ?_
    have hEdge : (spacesEdgeOfHom φ).edge = f.edge :=
      congrArg Edge.edge (spacesEdgeOfHom_spacesHom (X := A₀) (Y := B₀) f)
    exact isIso_homMk_of_edge_eq f _ hEdge.symm hIso
  have : A₀.obj.KanComplex := A₀.property
  have : B₀.obj.KanComplex := B₀.property
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hx' : IsWeaklyContractible B₀.obj := by
    rwa [spaces.vertexEquiv_ofKan] at hx
  have hB : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from B₀.obj) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan (stdSimplex.isTerminalObj₀.from B₀.obj)).1
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B₀.obj).1 hx')
  let K_A : KanHomotopyCategory.{u} := ⟨A₀.obj, inferInstance⟩
  let K_B : KanHomotopyCategory.{u} := ⟨B₀.obj, inferInstance⟩
  let K_0 : KanHomotopyCategory.{u} := ⟨Δ[0], kanComplex_standardPoint⟩
  have : IsIso (KanHomotopyCategory.classOf (X := K_A) (Y := K_B) φ.hom) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv
  have : IsIso (KanHomotopyCategory.classOf (X := K_B) (Y := K_0)
      (stdSimplex.isTerminalObj₀.from B₀.obj)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  have hEq : stdSimplex.isTerminalObj₀.from A₀.obj =
      φ.hom ≫ stdSimplex.isTerminalObj₀.from B₀.obj :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hA : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A₀.obj) := by
    rw [hEq]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := K_A) (Y := K_0) _).1
      (by rw [KanHomotopyCategory.classOf_comp (Y := K_B)]; infer_instance)
  rw [spaces.vertexEquiv_ofKan]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse hA

/-- The inverse of `squarePosetRev : SquarePoset ⥤ SquarePosetᵒᵖ`. -/
private def squarePosetRevInv : SquarePoset.{u}ᵒᵖ ⥤ SquarePoset.{u} where
  obj p := ⟨(p.unop.down.1.rev, p.unop.down.2.rev)⟩
  map h := homOfLE (show (⟨_⟩ : SquarePoset.{u}) ≤ ⟨_⟩ from
    ⟨Fin.rev_le_rev.2 (leOfHom h.unop).1, Fin.rev_le_rev.2 (leOfHom h.unop).2⟩)

/-- Reversing `squareIsoNerve.inv` along `squareOpIso.hom`. -/
private theorem squareIsoNerve_op_rev :
    opFunctor.map squareIsoNerve.{u}.inv ≫ squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom =
      (nerveOpIso SquarePoset.{u}).inv ≫ nerveMap squarePosetRevInv.{u} := by
  have h1 : squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom ≫ nerveMap squarePosetRev.{u} =
      opFunctor.map squareIsoNerve.{u}.hom ≫ (nerveOpIso SquarePoset.{u}).inv := by
    rw [squareIsoNerve_rev.{u}, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hNComp : nerveMap squarePosetRev.{u} ≫ nerveMap squarePosetRevInv.{u} =
      𝟙 (nerve SquarePoset.{u}) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    obtain ⟨⟨a, b⟩⟩ := c.obj i
    apply ULift.ext; apply Prod.ext <;> exact Fin.rev_rev _
  have h2 : squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom =
      opFunctor.map squareIsoNerve.{u}.hom ≫
        (nerveOpIso SquarePoset.{u}).inv ≫ nerveMap squarePosetRevInv.{u} := by
    calc squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom
        = squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom ≫
            (nerveMap squarePosetRev.{u} ≫ nerveMap squarePosetRevInv.{u}) := by
          rw [hNComp, Category.comp_id]
      _ = (squareOpIso.{u}.hom ≫ squareIsoNerve.{u}.hom ≫
            nerveMap squarePosetRev.{u}) ≫ nerveMap squarePosetRevInv.{u} := by
          simp only [Category.assoc]
      _ = opFunctor.map squareIsoNerve.{u}.hom ≫
            (nerveOpIso SquarePoset.{u}).inv ≫ nerveMap squarePosetRevInv.{u} := by
          rw [h1, Category.assoc]
  rw [h2, ← Category.assoc, ← opFunctor.map_comp, Iso.inv_hom_id, opFunctor.map_id, Category.id_comp]

/-- Reversal of `squareNerveLiftCat` on the poset `SquarePosetᵒᵖ`. -/
private theorem squareNerveLiftCat_op_rev :
    nerveMap squarePosetRev.{u + 1} ≫ (nerveOpIso SquarePoset.{u + 1}).hom ≫
      opFunctor.map squareNerveLiftCat ≫ (liftedOpposite (nerve SquarePoset.{u})).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso SquarePoset.{u}).inv =
      squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap squarePosetRev.{u}) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
  apply ULift.ext
  have hObj (i : Fin (d.unop.len + 1)) :
      ((nerveMap squarePosetRev.{u + 1} ≫ (nerveOpIso SquarePoset.{u + 1}).hom ≫
        opFunctor.map squareNerveLiftCat ≫ (liftedOpposite (nerve SquarePoset.{u})).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso SquarePoset.{u}).inv).app d c).down.obj i =
      ((squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap squarePosetRev.{u})).app d c).down.obj i := by
    change op (⟨((opObjEquiv ((nerveOpIso SquarePoset.{u + 1}).hom.app d
      (c ⋙ squarePosetRev.{u + 1}))).obj i.rev).down⟩ : SquarePoset.{u}) = _
    have h1 := nerveOpIso_hom_app_obj SquarePoset.{u + 1} (c ⋙ squarePosetRev.{u + 1}) i.rev
    rw [h1, Fin.rev_rev]; rfl
  exact CategoryTheory.Functor.ext hObj (fun _ _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Vertex evaluation for the `inr` branch of `op_horn20RightConeIsoSquare`. -/
private theorem op_horn20RightConeIsoSquare_inr_vertex :
    horn20OpIsoHorn22.{u + 1}.inv ≫
      opFunctor.map (horn20IsoNerveSpan.{u + 1}.hom ≫
        nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
        joinSpanNerveIsoSquare.{u + 1}.hom) ≫
      (nerveOpIso SquarePoset.{u + 1}).inv ≫ nerveMap squarePosetRevInv.{u + 1} =
    horn22IsoNerveCospan.{u + 1}.hom ≫
      nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
      joinCospanNerveIsoSquare.{u + 1}.hom := by
  apply nerve_poset_hom_ext; intro x
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, stdSimplex.obj₀Equiv x.1 = k := ⟨_, rfl⟩
  have hxe : x = ⟨stdSimplex.obj₀Equiv.symm k, by
      rw [horn_obj]; intro huniv
      have h : (if k = 0 then (1 : Fin 3) else 0) ∈ Set.range
          (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm k)) ∪ {2} := by
        rw [huniv]; trivial
      rcases h with ⟨i, hi⟩ | h2
      · fin_cases i
        change k = if k = 0 then 1 else 0 at hi
        fin_cases k <;> exact absurd hi (by decide)
      · change (if k = 0 then (1 : Fin 3) else 0) = 2 at h2
        fin_cases k <;> exact absurd h2 (by decide)⟩ := by
    apply Subtype.ext
    change x.1 = stdSimplex.obj₀Equiv.symm k
    rw [← hk]
    exact (stdSimplex.obj₀Equiv.symm_apply_apply x.1).symm
  rw [hxe]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  fin_cases k
  · rfl
  · rfl
  · rfl

/-- `inr` branch of `op_horn20RightConeIsoSquare`. -/
private theorem op_horn20RightConeIsoSquare_inr :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
        (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv ≫
        opFunctor.map horn20RightConeIsoSquare.{u + 1}.hom) ≫
      squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom := by
  have hInv_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (0 : Fin 3) : SSet.{u + 1}).op ≫
      (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv =
      opFunctor.map (simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) := by
    rw [Iso.comp_inv_eq]
    exact (oppositeUnderJoinSimplexIso_fixed (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).symm
  have hL : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
        (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv ≫
        opFunctor.map horn20RightConeIsoSquare.{u + 1}.hom) ≫
      squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
      horn20OpIsoHorn22.inv ≫
        opFunctor.map (horn20IsoNerveSpan.hom ≫
          nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
          joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv) ≫
        squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom := by
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), hInv_inr]
    congr 1
    rw [← Category.assoc (opFunctor.map (simplicialJoinInl _ _)), ← opFunctor.map_comp]
    congr 2
    dsimp only [horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.prod_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
  have hR' : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
        joinCospanNerveIsoSquare.hom := by
    dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
  have hA : horn20IsoNerveSpan.{u + 1}.hom ≫
      nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
      joinSpanNerveIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.inv =
      (horn20IsoNerveSpan.{u + 1}.hom ≫
        nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
        joinSpanNerveIsoSquare.{u + 1}.hom) ≫ squareIsoNerve.{u + 1}.inv := by
    rw [Category.assoc, Category.assoc]
  have hL' : opFunctor.map (horn20IsoNerveSpan.{u + 1}.hom ≫
        nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
        joinSpanNerveIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.inv) ≫
      squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
      opFunctor.map (horn20IsoNerveSpan.{u + 1}.hom ≫
        nerveMap (Join.inclLeft SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
        joinSpanNerveIsoSquare.{u + 1}.hom) ≫
        (nerveOpIso SquarePoset.{u + 1}).inv ≫ nerveMap squarePosetRevInv.{u + 1} := by
    rw [hA, opFunctor.map_comp, Category.assoc, squareIsoNerve_op_rev.{u + 1}]
  rw [hL, hR', hL']
  exact op_horn20RightConeIsoSquare_inr_vertex

/-- Helper: comparing `horn20RightConeIsoSquare` and `horn22LeftConeIsoSquare` under `opFunctor`. -/
private theorem op_horn20RightConeIsoSquare :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
      (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv ≫
      opFunctor.map horn20RightConeIsoSquare.{u + 1}.hom =
    horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareOpIso.{u + 1}.inv := by
  have hInv_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (0 : Fin 3) : SSet.{u + 1}).op ≫
      (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) := by
    change simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (0 : Fin 3) : SSet.{u + 1}).op ≫
      (opUnderJoin0Iso (horn 2 (0 : Fin 3) : SSet.{u + 1})).inv = _
    exact opUnderJoin0Iso_inv_inl (horn 2 (0 : Fin 3) : SSet.{u + 1})
  apply (cancel_mono (squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom)).1
  have hR : (horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareOpIso.{u + 1}.inv) ≫
      squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
      horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hR]
  apply nerve_poset_join_hom_ext
  · apply nerve_poset_hom_ext; intro y
    have hL : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
          (oppositeUnderJoinSimplexIso (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⦋0⦌).inv ≫
          opFunctor.map horn20RightConeIsoSquare.{u + 1}.hom) ≫
        squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (stdZeroIsoNerveDiscretePUnit.hom ≫
            nerveMap (Join.inclRight SpanPoset.{u + 1} (Discrete PUnit.{u + 2})) ≫
            joinSpanNerveIsoSquare.hom ≫ squareIsoNerve.inv) ≫
          squareOpIso.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
        ← Category.assoc (simplicialJoinInl _ _), hInv_inl, Category.assoc]
      congr 1
      rw [← Category.assoc (opFunctor.map (simplicialJoinInr _ _)), ← opFunctor.map_comp]
      congr 2
      dsimp only [horn20RightConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        simplicialJoinInr_naturality, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    have hR' : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    rw [hL, hR']
    have hy : y = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    subst hy
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    rfl
  · exact op_horn20RightConeIsoSquare_inr

/-- Base identification of `siteOppositeCocone` on a square in `I` with `squarePosetRev ⋙ sq.op`. -/
private theorem siteOppositeCocone_square_eq {I : Type u} [SmallCategory I] (sq : SquarePoset.{u} ⥤ I) :
    let σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
      squareIsoNerve.{u + 1}.hom ≫ squareNerveLiftCat ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)
    let b : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
      horn20RightConeIsoSquare.{u + 1}.hom ≫ σ
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
      siteOppositeCocone b ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv =
    horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom ≫ squareNerveLiftCat ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squarePosetRev.{u} ⋙ sq.op)) := by
  intro σ b
  have hOpSq :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
        oppositeCoconeDiagram b =
      horn22LeftConeIsoSquare.hom ≫ squareOpIso.inv ≫ opFunctor.map σ := by
    unfold oppositeCoconeDiagram
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
      (oppositeUnderJoinSimplexIso _ ⦋0⦌).inv ≫ opFunctor.map (horn20RightConeIsoSquare.hom ≫ σ) = _
    rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ opFunctor.map σ) op_horn20RightConeIsoSquare
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
    oppositeCoconeDiagram b ≫ (liftedOpposite (nerve I)).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv = _
  rw [← Category.assoc, hOpSq, Category.assoc, Category.assoc]
  congr 1
  dsimp only [σ]
  rw [opFunctor.map_comp, opFunctor.map_comp, Category.assoc, Category.assoc]
  have hRev' : squareOpIso.{u + 1}.inv ≫ opFunctor.map squareIsoNerve.{u + 1}.hom =
      squareIsoNerve.{u + 1}.hom ≫ nerveMap squarePosetRev.{u + 1} ≫
        (nerveOpIso SquarePoset.{u + 1}).hom := by
    rw [← Category.assoc, squareIsoNerve_rev.{u + 1}, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc squareOpIso.inv, hRev', Category.assoc, Category.assoc]
  congr 1
  have hNatLift : opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) ≫
      (liftedOpposite (nerve I)).inv =
      (liftedOpposite (nerve SquarePoset.{u})).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (nerveMap sq)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; rfl
  have hNatOp : opFunctor.map (nerveMap sq) ≫ (nerveOpIso I).inv =
      (nerveOpIso SquarePoset.{u}).inv ≫ nerveMap sq.op := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  have hLiftOp : (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (nerveMap sq)) ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso SquarePoset.{u}).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq.op) := by
    rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, hNatOp, (SSet.uliftFunctor.{u + 1, u}).map_comp]
  have hRMap : (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squarePosetRev.{u} ⋙ sq.op)) =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap squarePosetRev.{u}) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq.op) := by
    rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp]; rfl
  have hStep1 : nerveMap squarePosetRev.{u + 1} ≫ (nerveOpIso SquarePoset.{u + 1}).hom ≫
        opFunctor.map squareNerveLiftCat ≫
        opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)) ≫
        (liftedOpposite (nerve I)).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv =
      (nerveMap squarePosetRev.{u + 1} ≫ (nerveOpIso SquarePoset.{u + 1}).hom ≫
        opFunctor.map squareNerveLiftCat ≫ (liftedOpposite (nerve SquarePoset.{u})).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso SquarePoset.{u}).inv) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq.op) := by
    rw [← Category.assoc (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq))),
      hNatLift, Category.assoc (liftedOpposite (nerve SquarePoset.{u})).inv, hLiftOp]
    rw [← Category.assoc ((liftedOpposite (nerve SquarePoset.{u})).inv),
      ← Category.assoc (opFunctor.map squareNerveLiftCat),
      ← Category.assoc ((nerveOpIso SquarePoset.{u + 1}).hom),
      ← Category.assoc (nerveMap squarePosetRev.{u + 1})]
  rw [hStep1, squareNerveLiftCat_op_rev, Category.assoc, ← hRMap]

/-- Generic simplicial bridge: if the opposite site cone of a commutative square in a small category
`I` is a limit cone for a strict Kan-complex presheaf `G : Iᵒᵖ ⥤ SSet.{u}`, then the image of the
square under `G` is homotopy Cartesian. -/
private theorem isHomotopyCartesian_of_isLimitDiagram_strictSiteCone
    {I : Type u} [SmallCategory I] (G : Iᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    {P A B S : I} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S)
    (w : fst ≫ f = snd ≫ g)
    (hLimG : IsLimitDiagram
      (siteOppositeCocone (horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
          squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map
            (nerveMap (commSquareDiagram.{u} fst snd f g w))) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG)) :
    letI := hG (op S)
    letI := hG (op A)
    letI := hG (op B)
    letI := hG (op P)
    IsHomotopyCartesian (G.map f.op) (G.map g.op) (G.map fst.op) (G.map snd.op) := by
  let sq : SquarePoset.{u} ⥤ I := commSquareDiagram.{u} fst snd f g w
  let σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
    squareIsoNerve.{u + 1}.hom ≫ squareNerveLiftCat ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq)
  let b : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
    horn20RightConeIsoSquare.{u + 1}.hom ≫ σ
  have hLim22 : IsLimitDiagram
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
        siteOppositeCocone b ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG) :=
    (isLimitDiagram_iff_of_iso horn20OpIsoHorn22.symm _).1 hLimG
  let : (G.obj (op S)).KanComplex := hG _
  let : (G.obj (op A)).KanComplex := hG _
  let : (G.obj (op B)).KanComplex := hG _
  let : (G.obj (op P)).KanComplex := hG _
  have hwG : G.map g.op ≫ G.map snd.op = G.map f.op ≫ G.map fst.op := by
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, w]
  have hSqFun : (squarePosetRev.{u} ⋙ sq.op) ⋙ G =
      strictSquareDiagram (G.map g.op) (G.map f.op) (G.map snd.op) (G.map fst.op) hwG := by
    let Fsq := (squarePosetRev.{u} ⋙ sq.op) ⋙ G
    let e₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
    let e₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
    let e₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
    let e₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
    have hm1 : Fsq.map e₁ = G.map g.op :=
      congrArg (fun m : B ⟶ S ↦ G.map m.op) (commSquareDiagram_map₄ fst snd f g w _)
    have hm2 : Fsq.map e₂ = G.map f.op :=
      congrArg (fun m : A ⟶ S ↦ G.map m.op) (commSquareDiagram_map₃ fst snd f g w _)
    have hm3 : Fsq.map e₃ = G.map snd.op :=
      congrArg (fun m : P ⟶ B ↦ G.map m.op) (commSquareDiagram_map₂ fst snd f g w _)
    have hm4 : Fsq.map e₄ = G.map fst.op :=
      congrArg (fun m : P ⟶ A ↦ G.map m.op) (commSquareDiagram_map₁ fst snd f g w _)
    have hwF : Fsq.map e₁ ≫ Fsq.map e₃ = Fsq.map e₂ ≫ Fsq.map e₄ := by
      rw [hm1, hm2, hm3, hm4]; exact hwG
    have h1 := strictSquareDiagram_eq Fsq e₁ e₂ e₃ e₄ hwF
    refine h1.symm.trans ?_
    simp only [hm1, hm2, hm3, hm4]
  have hDiag : strictKanDiagramNerve ((squarePosetRev.{u} ⋙ sq.op) ⋙ G) (fun _ ↦ hG _) =
      strictKanDiagramNerve
        (strictSquareDiagram (G.map g.op) (G.map f.op) (G.map snd.op) (G.map fst.op) hwG)
        (strictSquareDiagram_kanComplex _ _ _ _ _) := by
    have key {H₁ H₂ : SquarePoset.{u} ⥤ SSet.{u}} (heq : H₁ = H₂)
        (h₁ : ∀ a, (H₁.obj a).KanComplex) (h₂ : ∀ a, (H₂.obj a).KanComplex) :
        strictKanDiagramNerve H₁ h₁ = strictKanDiagramNerve H₂ h₂ := by subst heq; rfl
    exact key hSqFun _ _
  have hBaseEq := siteOppositeCocone_square_eq sq
  have hConeEq :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ horn20OpIsoHorn22.inv) ≫
        siteOppositeCocone b ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG =
      horn22LeftConeIsoSquare.hom ≫
        strictKanSquareNerve (G.map g.op) (G.map f.op) (G.map snd.op) (G.map fst.op) hwG := by
    have hR : horn22LeftConeIsoSquare.hom ≫
        strictKanSquareNerve (G.map g.op) (G.map f.op) (G.map snd.op) (G.map fst.op) hwG =
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom ≫ squareNerveLiftCat ≫
          strictKanDiagramNerve
            (strictSquareDiagram (G.map g.op) (G.map f.op) (G.map snd.op) (G.map fst.op) hwG)
            (strictSquareDiagram_kanComplex _ _ _ _ _) := by
      rw [strictKanSquareNerve_eq]
      rfl
    have hRestr : (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squarePosetRev.{u} ⋙ sq.op)) ≫
        strictKanDiagramNerve G hG =
        strictKanDiagramNerve ((squarePosetRev.{u} ⋙ sq.op) ⋙ G) (fun _ ↦ hG _) :=
      strictKanDiagramNerve_restrict (squarePosetRev.{u} ⋙ sq.op) G hG
    rw [hR, ← hDiag, ← hRestr]
    have hB := congrArg (· ≫ strictKanDiagramNerve G hG) hBaseEq
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hB
    exact hB
  rw [hConeEq] at hLim22
  exact ((isPullbackSquare_strictKanSquareNerve_iff_isHomotopyCartesian hwG).1 hLim22).flip

/-- Any strict Kan-complex presheaf `G : (SmallEtaleQc X)ᵒᵖ ⥤ SSet.{u}` whose diagram in `spaces`
is homotopic to a Nisnevich ∞-sheaf `F ∈ nisnevichSheaves X` pulls back along
`(equivSmallEtaleQc X).functor` to a Nisnevich Kan sheaf (`IsNisnevichKanSheaf`) on `EtaleQc X`. -/
theorem isNisnevichKanSheaf_of_strictKanDiagramNerve
    (F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌)
    (G : (SmallEtaleQc X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (hHom : AreHomotopic
      ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc X)).op)
        spaces.{u}).symm F.val)
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc X)).inv ≫
        strictKanDiagramNerve G hG)) :
    IsNisnevichKanSheaf ((equivSmallEtaleQc X).functor.op ⋙ G) where
  kan U := hG _
  empty_contractible := by
    let I := SmallEtaleQc X
    let c₀ : I := (equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)
    let v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌ :=
      ULift.up (SSet.opObjEquiv.symm (nerveVertex c₀))
    have hIso : Nonempty (HomotopyCategory.mk
        (((functionSpaceVertexEquiv _ _).symm F.val).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk
        (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫
          strictKanDiagramNerve G hG).app (op ⦋0⦌) v)) := by
      let ev := evalAtVertex v spaces.{u}
      obtain ⟨eF⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom
      have h1 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
          ((functionSpaceVertexEquiv _ _).symm F.val)) =
          ((functionSpaceVertexEquiv _ _).symm F.val).app (op ⦋0⦌) v := by
        rw [eval_vertex, diagramOf, Equiv.symm_apply_apply]
      have h2 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
          ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG)) =
          ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫
            strictKanDiagramNerve G hG).app (op ⦋0⦌) v := by
        rw [eval_vertex, diagramOf, Equiv.symm_apply_apply]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫
        (mapHomotopyCategory ev).mapIso eF ≪≫ eqToIso (congrArg HomotopyCategory.mk h2)⟩
    obtain ⟨eV⟩ := hIso
    have hSrc : spaces.vertexEquiv (((functionSpaceVertexEquiv _ _).symm F.val).app (op ⦋0⦌) v) =
        presheaves.kanValue F.val (nerveVertex c₀) := rfl
    have hTgt : (spaces.vertexEquiv (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫
        strictKanDiagramNerve G hG).app (op ⦋0⦌) v)).obj = G.obj (op c₀) := by
      have hv1 : ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌) v =
          ULift.up (nerveVertex (op c₀)) := by
        apply ULift.ext
        exact ComposableArrows.ext₀ rfl
      change (spaces.vertexEquiv ((strictKanDiagramNerve G hG).app (op ⦋0⦌)
        (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌) v))).obj = _
      rw [hv1]
      exact congrArg ObjectProperty.FullSubcategory.obj
        (spaces.vertexEquiv_ofKan ⟨G.obj (op c₀), hG (op c₀)⟩)
    have hBot : IsWeaklyContractible (spaces.vertexEquiv
        (((functionSpaceVertexEquiv _ _).symm F.val).app (op ⦋0⦌) v)).obj := by
      rw [hSrc]
      exact isWeaklyContractible_kanValue_bot F
    rw [← hTgt]
    exact isWeaklyContractible_of_spaces_iso eV hBot
  distinguished {U W V} j p hDist := by
    let I := SmallEtaleQc X
    let eS := (equivSmallEtaleQc X).functor
    have hw : eS.map (EtaleQc.pbFst j p) ≫ eS.map j = eS.map (EtaleQc.pbSnd j p) ≫ eS.map p := by
      rw [← eS.map_comp, ← eS.map_comp, EtaleQc.pb_condition j p]
    let b := horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
      squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap (commSquareDiagram.{u} (eS.map (EtaleQc.pbFst j p)) (eS.map (EtaleQc.pbSnd j p))
          (eS.map j) (eS.map p) hw))
    have hLimF : IsLimitDiagram (sitePresheafCone F.val b) :=
      isLimitDiagram_sitePresheafCone_of_mem_nisnevichSheaves j p hDist F
    have hLimG := (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left (siteOppositeCocone b))).1 hLimF
    exact isHomotopyCartesian_of_isLimitDiagram_strictSiteCone G hG
      (eS.map (EtaleQc.pbFst j p)) (eS.map (EtaleQc.pbSnd j p)) (eS.map j) (eS.map p) hw hLimG

/-- **Nisnevich excision / strictification:** every Nisnevich ∞-sheaf `F ∈ nisnevichSheaves X`
rectifies to a strict Kan-complex presheaf `G : (SmallEtaleQc X)ᵒᵖ ⥤ SSet.{u}` whose pullback
along `(equivSmallEtaleQc X).functor` satisfies `IsNisnevichKanSheaf`. -/
theorem exists_strictNisnevichKanSheaf_of_mem_nisnevichSheaves
    (F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : (SmallEtaleQc X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
      AreHomotopic
        ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc X)).op)
          spaces.{u}).symm F.val)
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc X)).inv ≫
          strictKanDiagramNerve G hG) ∧
      IsNisnevichKanSheaf ((equivSmallEtaleQc X).functor.op ⋙ G) := by
  let I := SmallEtaleQc X
  let F₀ : (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) ⟶ spaces.{u} :=
    (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom ≫
      (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) spaces.{u}).symm F.val
  obtain ⟨G, hG, hHom₀⟩ := exists_strictKanDiagramNerve_areHomotopic F₀
  have hHom : AreHomotopic
      ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) spaces.{u}).symm F.val)
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG) := by
    have h1 := hHom₀.comp_left ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv)
    have h2 : (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ F₀ =
        (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) spaces.{u}).symm F.val := by
      dsimp only [F₀]
      rw [← Category.assoc, ← (SSet.uliftFunctor.{u + 1, u}).map_comp, Iso.inv_hom_id,
        (SSet.uliftFunctor.{u + 1, u}).map_id, Category.id_comp]
    rwa [h2] at h1
  exact ⟨G, hG, hHom, isNisnevichKanSheaf_of_strictKanDiagramNerve F G hG hHom⟩

end Excision

end

end HigherToposTheory.NisnevichExcision
