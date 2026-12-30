module

public import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
public import HigherToposTheory.Chapter3.CartesianEquivalences
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.CartesianFibrationExtension
import HigherToposTheory.Chapter3.CartesianTrivialFibrations
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter3.MarkedCartesianModel
import HigherToposTheory.Chapter3.MarkedMappingSpaces
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.JoinRealizationEquivalence
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RightAnodyneJoins
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# HTT Lemma 6.3.3.6 over an arbitrary simplicial set

HTT Lemma 6.3.3.6 (April 2017, printed pp. 607–608): let `p : X ⟶ K ⋆ Δ⁰` be a Cartesian
fibration of simplicial sets, classified by a colimit diagram `K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`, and let `s` be a
Cartesian section of `p`. Then `s` is a `p`-colimit diagram
(`isPRelativeColimitDiagram_of_isCartesianSection`). Here `K` is an arbitrary simplicial set.

The printed proof begins "by virtue of Corollary 3.3.1.2, we may suppose that `S` is an
∞-category". The quasicategory case is
`isPRelativeColimitDiagram_of_isCartesianSection_of_restriction`, whose hypothesis is the
categorical equivalence `C̄ ⟶ C` of HTT Proposition 3.3.3.1. This module carries out the
reduction.

* **The base.** Let `j : K ⟶ K'` be the quasicategory replacement. It is inner anodyne, so it is
  right anodyne and cofinal, and `J = j ⋆ Δ⁰ : K ⋆ Δ⁰ ⟶ K' ⋆ Δ⁰` is right anodyne (HTT
  Lemma 4.2.3.6) and a categorical equivalence (HTT Corollary 4.2.1.3).
* **The fibration** (HTT Corollary 3.3.1.2,
  `IsCartesianFibration.exists_extension_of_categoricalEquivalence`). There is a Cartesian
  fibration `q : Y ⟶ K' ⋆ Δ⁰` and a Cartesian equivalence `f : X♮ ⟶ (J^* Y)♮` over `K ⋆ Δ⁰`.
* **The classification and the colimit condition.** The classification of `X♮` is a zigzag of
  Cartesian equivalences, so `f` transports it to `J^* Y`. HTT Proposition 3.3.3.1 over the
  original base then makes the restriction of Cartesian sections of `J^* Y` a categorical
  equivalence. Restriction along the marked anodyne maps `(K ⋆ Δ⁰)♯ ⟶ (K' ⋆ Δ⁰)♯` and
  `K♯ ⟶ K'♯` is a trivial Kan fibration on Cartesian sections, so the restriction of Cartesian
  sections of `Y` is a categorical equivalence as well
  (`categoricalEquivalences_cartesianConeSectionRestriction_of_pullback`). No extension of the
  classifying diagram to `K' ⋆ Δ⁰` is needed.
* **The section.** `s ≫ f` is a Cartesian section of `J^* Y`. It extends along the marked anodyne
  map `(K ⋆ Δ⁰)♯ ⟶ (K' ⋆ Δ⁰)♯` to a Cartesian section `s'` of `q`, and `s'` is a `q`-colimit
  diagram by the quasicategory case.
* **The relative colimit.** HTT Proposition 4.3.1.7 restricts `s'` along `J` (`j` is cofinal),
  and HTT Proposition 4.3.1.5(4) makes `s ≫ f` a `J^* q`-colimit diagram. Finally
  `isRelativeColimitDiagram_of_isCartesianEquivalence` transports the relative colimit back
  along `f`. This is the one direction of HTT Proposition 4.3.1.6 that is needed, for maps of
  Cartesian fibrations over a base that need not be a quasicategory; Proposition 4.3.1.6 itself
  requires ∞-categories. In the Cartesian model structure over `K ⋆ Δ⁰` (HTT Proposition 3.1.3.7)
  factor `f` as a trivial cofibration `i` followed by a fibration `π`. Then `π` is a trivial
  fibration, so a trivial Kan fibration on total spaces, and HTT Proposition 4.3.1.5(1) and (2)
  move the relative colimit from `s ≫ f = (s ≫ i) ≫ π` to `s ≫ i`. Since `X♮` is fibrant, `i` has
  a retraction over the base, and relative colimits pass to retracts over the base
  (`isRelativeColimitDiagram_of_retract`).
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (rightAnodyneExtensions rightFibrations_le_innerFibrations)
open SSet (categoricalEquivalences innerAnodyneExtensions)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Relative colimits along retracts and trivial fibrations -/

/-- **Relative colimits pass to retracts over the base.** Let `f : X ⟶ S` and `g : W ⟶ S` be
maps with maps `i : X ⟶ W` and `r : W ⟶ X` over `S` such that `i ≫ r = 𝟙 X`. If `p ≫ i` is a
`g`-colimit diagram, then `p` is an `f`-colimit diagram. A lifting problem for `p` is pushed
forward along `i`, solved in `W`, and pulled back along `r`. -/
theorem isRelativeColimitDiagram_of_retract {K X W S : SSet.{u}} {f : X ⟶ S} {g : W ⟶ S}
    (i : X ⟶ W) (r : W ⟶ X) (hir : i ≫ r = 𝟙 X) (hi : i ≫ g = f) (hr : r ≫ f = g)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (h : IsRelativeColimitDiagram g (p ≫ i)) : IsRelativeColimitDiagram f p := by
  rw [isRelativeColimitDiagram_iff_shared] at h ⊢
  intro A B j hj
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let s := simplicialJoinBifunctor.map (k ×ₘ 𝟙 A)
  let t := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let left := simplicialJoinBifunctor.map (𝟙 L ×ₘ j)
  let right := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  have w : s ≫ left = t ≫ right := by
    dsimp only [s, t, left, right]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  let v := pushout.desc left right w
  have hs : pushout.inl s t ≫ v = left := pushout.inl_desc _ _ _
  have ht : pushout.inr s t ≫ v = right := pushout.inr_desc _ _ _
  let po := IsPushout.of_hasPushout s t
  refine LeanFormalizations.Quasicategories.hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    j k p f po hs ht ?_
  intro top bottom sq hDiagram
  have over : CommSq (top ≫ i) v g bottom := ⟨by rw [Category.assoc, hi]; exact sq.w⟩
  obtain ⟨lift⟩ := (LeanFormalizations.Quasicategories.hasLift_of_joinExtensionsRelativeComparison
    j k g po hs ht over (by
      have e : LeanFormalizations.Quasicategories.simplicialJoinInl L A ≫ pushout.inl s t ≫
          (top ≫ i) = p ≫ i := by
        rw [← hDiagram]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      exact (congrArg (fun t ↦ HasLiftingProperty j
        (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison k t g)) e).mpr
        (h j hj))).exists_lift
  refine CommSq.HasLift.mk' ⟨lift.l ≫ r, ?_, ?_⟩
  · calc v ≫ lift.l ≫ r = (v ≫ lift.l) ≫ r := (Category.assoc _ _ _).symm
      _ = (top ≫ i) ≫ r := congrArg (· ≫ r) lift.fac_left
      _ = top := by rw [Category.assoc, hir, Category.comp_id]
  · rw [Category.assoc, hr]
    exact lift.fac_right

private theorem innerFibration_of_trivialKanFibrations {A B : SSet.{u}} {e : A ⟶ B}
    (he : trivialKanFibrations e) : SSet.InnerFibration e := by
  rw [SSet.innerFibration_iff]
  intro U V i hi
  have hmono : monomorphisms SSet.{u} i := by
    cases hi with
    | intro _ _ _ => exact monomorphisms.infer_property _
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at he
  exact he i hmono

/-- **Relative colimits along a trivial Kan fibration** (HTT Proposition 4.3.1.5(1) and (2)).
Let `π : W ⟶ X` be a trivial Kan fibration and `q : X ⟶ S` an inner fibration. If `w ≫ π` is a
`q`-colimit diagram, then `w` is a `(π ≫ q)`-colimit diagram. -/
theorem isRelativeColimitDiagram_comp_of_trivialKanFibrations {K W X S : SSet.{u}} {π : W ⟶ X}
    (hπ : trivialKanFibrations π) (q : X ⟶ S) [SSet.InnerFibration q]
    (w : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ W) (h : IsRelativeColimitDiagram q (w ≫ π)) :
    IsRelativeColimitDiagram (π ≫ q) w := by
  have : SSet.InnerFibration π := innerFibration_of_trivialKanFibrations hπ
  exact (isRelativeColimitDiagram_iff_comp π q h).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hπ w)

open MarkedSSet in
/-- **Relative colimits along a Cartesian equivalence over an arbitrary base.** Let
`p : X ⟶ S` and `p' : X' ⟶ S` be Cartesian fibrations over an arbitrary simplicial set `S` and
`f : X♮ ⟶ X'♮` a Cartesian equivalence over `S`. If `s ≫ f` is a `p'`-colimit diagram, then `s`
is a `p`-colimit diagram. This is one direction of HTT Proposition 4.3.1.6 for maps of Cartesian
fibrations; the printed proposition requires ∞-categories.

In the Cartesian model structure over `S` (HTT Proposition 3.1.3.7) factor `f` as a trivial
cofibration `i` followed by a fibration `π`. By two out of three `π` is a trivial fibration, so
its map of total spaces is a trivial Kan fibration, and `s ≫ i` is a `(π ≫ p')`-colimit diagram
(`isRelativeColimitDiagram_comp_of_trivialKanFibrations`). The object `X♮` is fibrant
(HTT Proposition 3.1.4.1), so `i` has a retraction over `S`, and
`isRelativeColimitDiagram_of_retract` concludes. -/
theorem isRelativeColimitDiagram_of_isCartesianEquivalence {K X X' S : SSet.{u}}
    {p : X ⟶ S} {p' : X' ⟶ S} (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p')
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural p' hp') p')
    (hf : IsCartesianEquivalence f) (s : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (h : IsRelativeColimitDiagram p' (s ≫ f.left.hom)) : IsRelativeColimitDiagram p s := by
  let : SSet.InnerFibration p' := hp'.1
  obtain ⟨M, -, hC, hW, -, -⟩ := exists_cartesianModelCategory S
  let := M
  let F := factorizationData (trivialCofibrations (MarkedSSetOver S))
    (fibrations (MarkedSSetOver S)) f
  have hiC : cofibrationsOver S F.i := by
    have h := F.hi.1
    rwa [hC] at h
  have hiW : IsCartesianEquivalence F.i := by
    have h := F.hi.2
    rw [hW] at h
    exact h
  have hpW : weakEquivalences (MarkedSSetOver S) F.p :=
    (weakEquivalences (MarkedSSetOver S)).of_precomp F.i F.p F.hi.2
      (by rw [F.fac, hW]; exact hf)
  have hpT : (cofibrationsOver S).rlp F.p := by
    rw [← hC, cofibrations_rlp]
    exact ⟨F.hp, hpW⟩
  let ι : X ⟶ F.Z.left.obj := F.i.left.hom
  let π : F.Z.left.obj ⟶ X' := F.p.left.hom
  have hπ : trivialKanFibrations π := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact ((rlp_cofibrationsOver_iff F.p).1 hpT).1
  obtain ⟨r, hr⟩ := isCartesianFibrant_natural p hp F.i hiC hiW (𝟙 _)
  have hfac : ι ≫ π = f.left.hom := congrArg (fun g ↦ g.left.hom) F.fac
  have hw : IsRelativeColimitDiagram (π ≫ p') (s ≫ ι) :=
    isRelativeColimitDiagram_comp_of_trivialKanFibrations hπ p' _
      (by rwa [Category.assoc, hfac])
  have hZ : π ≫ p' = F.Z.hom.hom := congrArg Hom.hom (Over.w F.p)
  rw [hZ] at hw
  have hir : ι ≫ r.left.hom = 𝟙 X := congrArg (fun g ↦ g.left.hom) hr
  have hι : ι ≫ F.Z.hom.hom = p := congrArg Hom.hom (Over.w F.i)
  have hr' : r.left.hom ≫ p = F.Z.hom.hom := congrArg Hom.hom (Over.w r)
  exact isRelativeColimitDiagram_of_retract ι r.left.hom hir hι hr' s hw

/-! ### The restriction of Cartesian sections across the base change -/

private theorem flatMapOverPrecomp_comp' {S : SSet.{u}} {X Y W : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ W) (Z : MarkedSSetOver S) :
    MarkedSSet.flatMapOverPrecomp (f ≫ g) Z =
      MarkedSSet.flatMapOverPrecomp g Z ≫ MarkedSSet.flatMapOverPrecomp f Z :=
  congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverPrecomp_comp f g Z)

private theorem categoricalEquivalences_of_trivialKanFibrations' {A B : SSet.{u}} {e : A ⟶ B}
    (he : trivialKanFibrations e) : categoricalEquivalences e := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at he
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms he

open MarkedSSet in
/-- **The restriction of Cartesian sections across a base change of cones.** Let `j : K ⟶ K'`
be right anodyne and monic, `J = j ⋆ Δ⁰`, and `q : Y ⟶ K' ⋆ Δ⁰` a Cartesian fibration. If the
restriction of Cartesian sections of the marked pullback `J^* Y♮` from `K ⋆ Δ⁰` to `K` is a
categorical equivalence, so is the restriction of Cartesian sections of `Y♮` from `K' ⋆ Δ⁰` to
`K'`. The two restrictions are related by restriction along `J♯` and `j♯`, which are marked
anodyne, hence trivial Kan fibrations on Cartesian sections. -/
theorem categoricalEquivalences_cartesianConeSectionRestriction_of_pullback {K K' Y : SSet.{u}}
    {j : K ⟶ K'} [Mono j] (hj : rightAnodyneExtensions j)
    (q : Y ⟶ simplicialRightCone K') (hq : IsCartesianFibration q)
    (h : categoricalEquivalences (flatMapOverPrecomp
      (sharpDiagramRestriction (simplicialRightConeDiagram.app K) (𝟙 _))
      ((Over.pullback (sharp.map (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))))).obj
        (coneNaturalFibration q hq)))) :
    categoricalEquivalences (cartesianConeSectionRestriction q hq) := by
  let J : simplicialRightCone K ⟶ simplicialRightCone K' :=
    simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let iS := simplicialRightConeDiagram.app K
  let iT := simplicialRightConeDiagram.app K'
  let Yn := coneNaturalFibration q hq
  have hJ : rightAnodyneExtensions J :=
    (isRightAnodyne_iff_rightAnodyneExtensions J).1 (isRightAnodyne_simplicialJoin_map_point j)
  have hnat : iS ≫ J = j ≫ iT := simplicialJoinInl_naturality j (𝟙 (Δ[0] : SSet.{u}))
  let a : (Over.map (sharp.map J)).obj (sharpDiagram (iS ≫ 𝟙 (simplicialRightCone K))) ⟶
      sharpDiagram (iT ≫ 𝟙 (simplicialRightCone K')) :=
    Over.homMk (sharp.map j) (by
      change sharp.map j ≫ sharp.map (iT ≫ 𝟙 _) = sharp.map (iS ≫ 𝟙 _) ≫ sharp.map J
      rw [← sharp.map_comp, ← sharp.map_comp, Category.comp_id, Category.comp_id, hnat])
  let b : (Over.map (sharp.map J)).obj (sharpDiagram (𝟙 (simplicialRightCone K))) ⟶
      sharpDiagram (𝟙 (simplicialRightCone K')) :=
    Over.homMk (sharp.map J) (by
      change sharp.map J ≫ sharp.map (𝟙 _) = sharp.map (𝟙 _) ≫ sharp.map J
      rw [sharp.map_id, sharp.map_id, Category.comp_id, Category.id_comp])
  have hsq : a ≫ sharpDiagramRestriction iT (𝟙 _) =
      (Over.map (sharp.map J)).map (sharpDiagramRestriction iS (𝟙 _)) ≫ b := by
    apply Over.OverMorphism.ext
    change sharp.map j ≫ sharp.map iT = sharp.map iS ≫ sharp.map J
    rw [← sharp.map_comp, ← sharp.map_comp, hnat]
  have ha := categoricalEquivalences_of_trivialKanFibrations'
    (trivialKanFibrations_flatMapOverPrecomp a (markedAnodyne_sharp_map_of_rightAnodyne hj)
      (rlp_markedAnodyne_naturalHom hq) (Y := Yn))
  have hb := categoricalEquivalences_of_trivialKanFibrations'
    (trivialKanFibrations_flatMapOverPrecomp b (markedAnodyne_sharp_map_of_rightAnodyne hJ)
      (rlp_markedAnodyne_naturalHom hq) (Y := Yn))
  have hA : categoricalEquivalences
      (flatMapOverPrecomp ((Over.map (sharp.map J)).map (sharpDiagramRestriction iS (𝟙 _))) Yn) :=
    (categoricalEquivalences.arrow_mk_iso_iff
      (forget.mapArrow.mapIso (markedMapPullbackArrowIso J (sharpDiagramRestriction iS (𝟙 _))
        Yn))).2 h
  have hcomp : flatMapOverPrecomp (sharpDiagramRestriction iT (𝟙 _)) Yn ≫
      flatMapOverPrecomp a Yn =
      flatMapOverPrecomp b Yn ≫
        flatMapOverPrecomp ((Over.map (sharp.map J)).map (sharpDiagramRestriction iS (𝟙 _))) Yn := by
    rw [← flatMapOverPrecomp_comp', ← flatMapOverPrecomp_comp', hsq]
  exact categoricalEquivalences.of_postcomp _ _ ha
    (hcomp ▸ categoricalEquivalences.comp_mem _ _ hb hA)

/-! ### HTT Lemma 6.3.3.6 -/

open MarkedSSet in
/-- **HTT Lemma 6.3.3.6.** Let `K` be a simplicial set, `p : X ⟶ K ⋆ Δ⁰` a Cartesian fibration
classified by a colimit diagram `p̄ : K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ`, and `s` a Cartesian section of `p`.
Then `s` is a `p`-colimit diagram.

Following the printed proof, HTT Corollary 3.3.1.2 reduces to a quasicategory base: along the
quasicategory replacement `j : K ⟶ K'` the fibration extends to `q : Y ⟶ K' ⋆ Δ⁰` up to a
Cartesian equivalence `f : X♮ ⟶ (J^* Y)♮`, where `J = j ⋆ Δ⁰`. HTT Proposition 3.3.3.1 over
`K ⋆ Δ⁰` and `categoricalEquivalences_cartesianConeSectionRestriction_of_pullback` give the
hypothesis of the quasicategory case
`isPRelativeColimitDiagram_of_isCartesianSection_of_restriction` for `q` and an extension `s'` of
`s ≫ f`. HTT Propositions 4.3.1.7 and 4.3.1.5(4) bring the conclusion back to `s ≫ f`, and
`isRelativeColimitDiagram_of_isCartesianEquivalence` to `s`. -/
theorem isPRelativeColimitDiagram_of_isCartesianSection {K X : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) (hpbar : IsColimitDiagram pbar)
    (p : X ⟶ simplicialRightCone K) (hp : IsCartesianFibration p)
    (hcl : CartesianFibrationClassifiedBy (coneNaturalFibration p hp) pbar)
    (s : simplicialRightCone K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s)) :
    IsRelativeColimitDiagram p s := by
  -- The quasicategory replacement of the base.
  let K' := SSet.quasicategoryReplacement.obj K
  let j : K ⟶ K' := SSet.quasicategoryReplacementUnit.app K
  have hjI : innerAnodyneExtensions j := SSet.innerAnodyneExtensions_quasicategoryReplacementUnit K
  have : Mono j := (monomorphisms.iff _).1
    ((SSet.innerAnodyneExtensions_le.trans anodyneExtensions_le_monomorphisms) _ hjI)
  have hjR : rightAnodyneExtensions j := fun _ _ g hg ↦ hjI g (rightFibrations_le_innerFibrations g hg)
  have hjCof : IsCofinal j := isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions j).2 hjR)
  let J : simplicialRightCone K ⟶ simplicialRightCone K' :=
    simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  have hJR : rightAnodyneExtensions J :=
    (isRightAnodyne_iff_rightAnodyneExtensions J).1 (isRightAnodyne_simplicialJoin_map_point j)
  have hJC : SimplicialMap.IsCategoricalEquivalence J :=
    isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hjI)
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _))
  -- HTT Corollary 3.3.1.2.
  obtain ⟨Y, q, hq, hqS, f, hf⟩ := hp.exists_extension_of_categoricalEquivalence hJC
  let : SSet.InnerFibration q := hq.1
  let pb := IsPullback.of_hasPullback q J
  let X'n := MarkedSSetOver.mk (natural (pullback.snd q J) hqS) (pullback.snd q J)
  let Yn := coneNaturalFibration q hq
  -- The classification moves to the pullback `J^* Y`, and HTT Proposition 3.3.3.1 applies there.
  let P := (Over.pullback (sharp.map J)).obj Yn
  let hPb := isPullback_naturalHom_of_isPullback pb hq
  let e : X'n ≅ P := Over.isoMk hPb.isoPullback hPb.isoPullback_hom_snd
  have hclP : CartesianFibrationClassifiedBy P pbar :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f ≫ e.hom,
        (cartesianEquivalences _).comp_mem _ _ hf (isCartesianEquivalence_of_isIso e.hom)⟩)) hcl
  have hPrlp : markedAnodyne.rlp P.hom :=
    markedAnodyne.rlp.pullback_snd _ _ (rlp_markedAnodyne_naturalHom hq)
  have heP := (isColimitDiagram_iff_cartesianSectionRestriction pbar P hPrlp hclP).1 hpbar
  have heY : categoricalEquivalences (cartesianConeSectionRestriction q hq) :=
    categoricalEquivalences_cartesianConeSectionRestriction_of_pullback hjR q hq heP
  -- The Cartesian section `s ≫ f` of `J^* Y` extends to a Cartesian section of `q`.
  let φ : X ⟶ pullback q J := f.left.hom
  have hfw : φ ≫ pullback.snd q J = p := congrArg Hom.hom (Over.w f)
  let top : sharp.obj (simplicialRightCone K) ⟶ natural q hq :=
    (cartesianConeSection p hp s hs hcart).left ≫ f.left ≫ naturalBaseChangeMap pb hq
  have sq : CommSq top (sharp.map J) (naturalHom q hq) (𝟙 _) := ⟨by
    apply MarkedSSet.hom_ext
    change s ≫ φ ≫ pullback.fst q J ≫ q = J ≫ 𝟙 _
    rw [pullback.condition, ← Category.assoc φ, hfw, ← Category.assoc, hs,
      Category.id_comp, Category.comp_id]⟩
  have hlift := ((rlp_markedAnodyne_naturalHom hq) (sharp.map J)
    (markedAnodyne_sharp_map_of_rightAnodyne hJR)).sq_hasLift sq
  let sY : simplicialRightCone K' ⟶ Y := sq.lift.hom
  have hsY : sY ≫ q = 𝟙 _ := congrArg Hom.hom sq.fac_right
  have hJsY : J ≫ sY = (s ≫ φ) ≫ pullback.fst q J := by
    have h : J ≫ sY = s ≫ φ ≫ pullback.fst q J := congrArg Hom.hom sq.fac_left
    rw [h, Category.assoc]
  have hcartY : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K',
      IsCartesianEdge q (e ≫ sY) := fun e ↦ sq.lift.map_mem (mem_sharp_marked _ e)
  -- The quasicategory case, then HTT Propositions 4.3.1.7 and 4.3.1.5(4).
  have hY : IsRelativeColimitDiagram q sY :=
    isPRelativeColimitDiagram_of_isCartesianSection_of_restriction q hq heY sY hsY hcartY
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialRightCone K').Quasicategory :=
    quasicategory_simplicialJoin K' (Δ[0] : SSet.{u + 1})
  let : Y.Quasicategory := SSet.quasicategory_of_innerFibration q
  have hJY : IsRelativeColimitDiagram q (J ≫ sY) :=
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q hjCof
      sY).1 hY
  have hJY' : IsRelativeColimitDiagram q ((s ≫ φ) ≫ pullback.fst q J) :=
    (congrArg (fun t : simplicialRightCone K ⟶ Y ↦ IsRelativeColimitDiagram q t) hJsY).mp hJY
  have hX' : IsRelativeColimitDiagram (pullback.snd q J) (s ≫ φ) :=
    isRelativeColimitDiagram_of_isPullback pb _ hJY'
  -- Back along the Cartesian equivalence `f`.
  exact isRelativeColimitDiagram_of_isCartesianEquivalence hp hqS f hf s hX'

end

end HigherToposTheory
