module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.ConesOnProducts
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter5.DiagonalCofinal
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import all LeanFormalizations.Quasicategories.StraighteningInnerAnodyne

/-!
# Lifting cones

Let `κ` be a cardinal. We say that `q : X ⟶ Y` lifts `κ`-small cones if it has the right lifting
property with respect to `K ⟶ K^▷` for every `κ`-small `K`. For a map of quasicategories with
`κ`-filtered target this makes the source `κ`-filtered and `q` cofinal.

The main result, `IsRightConeInclusion.hasKappaConeLifts_sectionSpaceRestrictTo`, concerns sections
of a cocartesian fibration `p : X ⟶ S` over a cone `L^▷ ⟶ S`. If the fibre over the cone point is
`κ`-filtered and `L` is `κ`-small, then restriction of sections from `L^▷` to `L` lifts `κ`-small
cones. The lifting problem asks for a section over `K^▷ × L^▷` which is given on
`K^▷ × L ∪ K × L^▷`. This is again a cone, and its base is moved to the fibre over the cone
point by cocartesian transport.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint leftFibrations leftFibrations_le_innerFibrations sectionSpace
    functionSpaceDiagramPoint sectionSpaceHomEquiv IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories.Straightening
  (rightConeJoinPushout rightConeJoinComparison innerAnodyneExtensions_rightConeJoinComparison)

local notation "Cone[" K "]" => simplicialRightCone K
local notation "sInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "inlC[" K "]" => simplicialRightConeDiagram.app K

/-- `q` has the right lifting property with respect to the inclusions of the `κ`-small simplicial
sets into their right cones. -/
@[expose] def HasKappaConeLifts {X Y : SSet.{u}} (q : X ⟶ Y) (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, IsKappaSmall K κ → HasLiftingProperty (inlC[K]) q

namespace HasKappaConeLifts

variable {X Y Z : SSet.{u}} {κ : Cardinal.{v}}

/-- Isomorphisms lift cones. -/
theorem of_isIso (q : X ⟶ Y) [IsIso q] : HasKappaConeLifts q κ := fun _ _ ↦ inferInstance

/-- Composites of maps which lift cones lift cones. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : HasKappaConeLifts f κ) (hg : HasKappaConeLifts g κ) :
    HasKappaConeLifts (f ≫ g) κ := fun _ hK ↦
  have := hf hK
  have := hg hK
  inferInstance

/-- Lifting of cones is stable under base change. -/
theorem of_isPullback {X' Y' : SSet.{u}} {f : X' ⟶ X} {q' : X' ⟶ Y'} {q : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback f q' q g) (hq : HasKappaConeLifts q κ) : HasKappaConeLifts q' κ := fun _ hK ↦
  have := hq hK
  h.hasLiftingProperty _

/-- A quasicategory with a map to a `κ`-filtered one which lifts cones is `κ`-filtered. -/
theorem isKappaFiltered {q : X ⟶ Y} (hq : HasKappaConeLifts q κ) [X.Quasicategory]
    (hY : IsKappaFiltered Y κ) : IsKappaFiltered X κ := by
  refine ⟨inferInstance, hY.2.1, fun K hK f ↦ ?_⟩
  obtain ⟨g, hg⟩ := hY.2.2 hK (f ≫ q)
  have := hq hK
  have sq : CommSq f (inlC[K]) q g := ⟨hg.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- A map of quasicategories which lifts cones is cofinal if its target is `κ`-filtered. -/
theorem isCofinal {q : X ⟶ Y} (hq : HasKappaConeLifts q κ) [X.Quasicategory]
    (hY : IsKappaFiltered Y κ) : IsCofinal q := by
  let : Y.Quasicategory := hY.1
  refine (isCofinal_iff_isWeaklyContractible_pullback q).2 fun d ↦ ?_
  let r := simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ Y)
  have hr : IsLeftFibration r := isLeftFibration_simplicialUndercategoryProjection _
  have hP : HasKappaConeLifts (pullback.snd q r) κ :=
    of_isPullback (IsPullback.of_hasPullback q r) hq
  have : (pullback q r).Quasicategory := by
    have hr' : leftFibrations (pullback.fst q r) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback q r).flip
        ((isLeftFibration_iff_leftFibrations r).1 hr)
    let : InnerFibration (pullback.fst q r) :=
      (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hr')
    exact quasicategory_of_innerFibration (pullback.fst q r)
  exact (hP.isKappaFiltered (hY.simplicialUndercategory
    (hasCardinalLT_of_finite _ κ hY.2.1.aleph0_le) _)).isWeaklyContractible

end HasKappaConeLifts

private theorem exists_lift_join {K X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (a : K ⟶ X) (f : simplicialJoin K Δ[0] ⟶ S)
    (w : a ≫ p = simplicialJoinInl K Δ[0] ≫ f)
    (hfiber : ∀ a : K ⟶ pullback p (simplicialJoinInr K Δ[0] ≫ f),
      ∃ c : simplicialJoin K Δ[0] ⟶ pullback p (simplicialJoinInr K Δ[0] ≫ f),
        simplicialJoinInl K Δ[0] ≫ c = a) :
    ∃ c : simplicialJoin K Δ[0] ⟶ X, simplicialJoinInl K Δ[0] ≫ c = a ∧ c ≫ p = f := by
  let : InnerFibration p := (innerFibration_iff p).2 ((isCocartesianFibration_iff_shared p).1 hp).1
  let s := simplicialJoinInr K Δ[0] ≫ f
  let F : (Δ[1] : SSet.{u}) ⊗ K ⟶ S := coneCylinderCollapse K ≫ f
  have hF₀ : leftCylinderEndpoint 0 K ≫ F = a ≫ p := by
    dsimp only [F]
    rw [← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse]
    exact w.symm
  obtain ⟨H, hH₀, hHp, -⟩ :=
    MarkedSSet.exists_cocartesian_lift_leftCylinder hp a F (by
      rw [← hF₀, leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hH₀' : leftCylinderEndpoint 0 K ≫ H = a := by
    unfold leftCylinderEndpoint
    rwa [stdSimplex.δ_one_eq_const, SSet.comp_const] at hH₀
  let i₁ := leftCylinderEndpoint 1 K
  have hK : (i₁ ≫ H) ≫ p = stdSimplex.isTerminalObj₀.from K ≫ s := by
    rw [Category.assoc, hHp]
    dsimp only [F, i₁]
    rw [← Category.assoc,
      leftCylinderEndpoint_one_coneCylinderCollapse, Category.assoc]
  let a₁ : K ⟶ pullback p s := pullback.lift (i₁ ≫ H) (stdSimplex.isTerminalObj₀.from K) hK
  obtain ⟨c₁, hc₁⟩ := hfiber a₁
  let c : simplicialJoin K Δ[0] ⟶ X := c₁ ≫ pullback.fst p s
  have hc : simplicialJoinInl K Δ[0] ≫ c = i₁ ≫ H := by
    dsimp only [c]
    rw [← Category.assoc, hc₁, pullback.lift_fst]
  have hcp : c ≫ p = stdSimplex.isTerminalObj₀.from (simplicialJoin K Δ[0]) ≫ s := by
    dsimp only [c]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let L : rightConeJoinPushout i₁ ⟶ X := pushout.desc c H hc
  let B : simplicialJoin ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] ⟶ S := collapseCylinderCone K ≫ f
  let j := rightConeJoinComparison i₁
  have hj₀ : pushout.inl (sInl K Δ[0]) i₁ ≫ j =
      sMap (i₁ ×ₘ 𝟙 Δ[0]) := pushout.inl_desc _ _ _
  have hj₁ : pushout.inr (sInl K Δ[0]) i₁ ≫ j =
      sInl ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] := pushout.inr_desc _ _ _
  have hL : L ≫ p = j ≫ B := by
    apply pushout.hom_ext
    · have hB : simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 Δ[0]) ≫ B = c ≫ p := by
        dsimp only [B, i₁]
        rw [← Category.assoc, collapseCylinderCone_terminal, Category.assoc, hcp]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ p) (pushout.inl_desc c H hc))).trans
        (hB.symm.trans ((congrArg (· ≫ B) hj₀).symm.trans (Category.assoc _ _ _)))
    · have hB : simplicialJoinInl ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] ≫ B = H ≫ p := by
        dsimp only [B]
        rw [← Category.assoc, collapseCylinderCone_inl, hHp]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ p) (pushout.inr_desc c H hc))).trans
        (hB.symm.trans ((congrArg (· ≫ B) hj₁).symm.trans (Category.assoc _ _ _)))
  let sq : CommSq L j p B := ⟨hL⟩
  obtain ⟨l⟩ := ((innerAnodyneExtensions_rightConeJoinComparison i₁
    (terminalEndpoint_rightAnodyne K)) p ((innerFibration_iff p).1 inferInstance)
      |>.sq_hasLift sq).exists_lift
  obtain ⟨l', hl₀, hl₁⟩ : ∃ l' : simplicialJoin ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] ⟶ X,
      simplicialJoinInl ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] ≫ l' = H ∧ l' ≫ p = B :=
    ⟨l.l, (congrArg (· ≫ l.l) hj₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) l.fac_left).trans (pushout.inr_desc c H hc))), l.fac_right⟩
  refine ⟨simplicialJoinBifunctor.map (leftCylinderEndpoint 0 K ×ₘ 𝟙 Δ[0]) ≫ l', ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hl₀, hH₀']
  · rw [Category.assoc, hl₁]
    dsimp only [B]
    rw [← Category.assoc, collapseCylinderCone_initial, Category.id_comp]

/-- A cone in the base of a cocartesian fibration lifts, with prescribed restriction to the base of
the cone, if diagrams of this shape extend to cones in the fibre over the cone point. -/
theorem IsCocartesianFibration.exists_lift_rightCone {K X S : SSet.{u}}
    [S.Quasicategory] {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (a : K ⟶ X) (f : Cone[K] ⟶ S) (w : a ≫ p = inlC[K] ≫ f)
    (hfiber : ∀ a : K ⟶ pullback p (simplicialRightConePoint.app K ≫ f),
      ∃ c : Cone[K] ⟶ pullback p (simplicialRightConePoint.app K ≫ f), inlC[K] ≫ c = a) :
    ∃ c : Cone[K] ⟶ X, inlC[K] ≫ c = a ∧ c ≫ p = f := by
  exact exists_lift_join hp a f w hfiber

private theorem isKappaFiltered_pullback_congr {X S : SSet.{u}} {p : X ⟶ S} {κ : Cardinal.{v}}
    {a b : (Δ[0] : SSet) ⟶ S} (h : a = b) (ha : IsKappaFiltered (pullback p a) κ) :
    IsKappaFiltered (pullback p b) κ := by
  subst h
  exact ha

/-- The union product of two monomorphisms as a pushout of the products. -/
private theorem exists_isPushout_unionProd {L W K V : SSet.{u}} (i : L ⟶ W) (j : K ⟶ V) [Mono i]
    [Mono j] : ∃ (u₁ : W ⊗ K ⟶ Subcomplex.unionProd (Subcomplex.range i) (Subcomplex.range j))
      (u₂ : L ⊗ V ⟶ Subcomplex.unionProd (Subcomplex.range i) (Subcomplex.range j)),
      IsPushout (i ▷ K) (L ◁ j) u₁ u₂ ∧ u₁ ≫ (Subcomplex.unionProd _ _).ι = W ◁ j ∧
        u₂ ≫ (Subcomplex.unionProd _ _).ι = i ▷ V := by
  refine ⟨W ◁ Subcomplex.toRange j ≫ Subcomplex.unionProd.ι₁ _ _,
    Subcomplex.toRange i ▷ V ≫ Subcomplex.unionProd.ι₂ _ _, ?_, rfl, rfl⟩
  exact (Subcomplex.unionProd.isPushout _ _).of_iso'
    (asIso (Subcomplex.toRange i ⊗ₘ Subcomplex.toRange j))
    (whiskerLeftIso W (asIso (Subcomplex.toRange j)))
    (whiskerRightIso (asIso (Subcomplex.toRange i)) V) (Iso.refl _) rfl rfl rfl rfl

/-- Lifting along a right cone inclusion, if the fibres over the cone point are `κ`-filtered. -/
theorem IsRightConeInclusion.exists_lift {M W X S : SSet.{u}} [S.Quasicategory] {i : M ⟶ W}
    (hi : IsRightConeInclusion i) {κ : Cardinal.{v}} (hM : IsKappaSmall M κ) {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (a : M ⟶ X) (f : W ⟶ S) (w : a ≫ p = i ≫ f)
    (hf : ∀ x : Δ[0] ⟶ W, (∀ y, y ≫ i ≠ x) → IsKappaFiltered (pullback p (x ≫ f)) κ) :
    ∃ c : W ⟶ X, i ≫ c = a ∧ c ≫ p = f := by
  obtain ⟨e, rfl⟩ := hi
  have hpt : IsKappaFiltered (pullback p (simplicialRightConePoint.app M ≫ e.hom ≫ f)) κ := by
    refine isKappaFiltered_pullback_congr (Category.assoc _ _ _)
      (hf (simplicialRightConePoint.app M ≫ e.hom) fun y hy ↦ comp_diagram_ne_point M y ?_)
    rwa [← Category.assoc, cancel_mono] at hy
  obtain ⟨c, hc, hc'⟩ := hp.exists_lift_rightCone a (e.hom ≫ f) (by rw [w, Category.assoc])
    fun g ↦ (hpt.2.2 hM g)
  exact ⟨e.inv ≫ c, by simp [hc], by simp [hc']⟩

/-- The family of a composite `K ⟶ K' ⟶ Map_Y(B, X)`. -/
theorem sectionSpaceHomEquiv_precomp {B X Y K K' : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y)
    (k : K ⟶ K') (s : K' ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g K (k ≫ s)).val = B ◁ k ≫ (sectionSpaceHomEquiv p g K' s).val := by
  change uncurry ((k ≫ s) ≫ pullback.fst _ _) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

/-- Sections of a cocartesian fibration with `κ`-filtered fibres over the cone point: restriction
from a cone to its `κ`-small base lifts `κ`-small cones. -/
theorem IsRightConeInclusion.hasKappaConeLifts_sectionSpaceRestrictTo {L W X S : SSet.{u}}
    [S.Quasicategory] {i : L ⟶ W} (hi : IsRightConeInclusion i) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hL : IsKappaSmall L κ) {p : X ⟶ S} (hp : IsCocartesianFibration p)
    {g : W ⟶ S} {g' : L ⟶ S} (hg : i ≫ g = g')
    (hf : ∀ x : Δ[0] ⟶ W, (∀ y, y ≫ i ≠ x) → IsKappaFiltered (pullback p (x ≫ g)) κ) :
    HasKappaConeLifts (sectionSpaceRestrictTo p i hg) κ := fun K hK ↦ ⟨fun {t b} sq ↦ by
  have := hi.mono
  have hj : IsRightConeInclusion (inlC[K]) := ⟨Iso.refl _, Category.comp_id _⟩
  have := hj.mono
  let t' := sectionSpaceHomEquiv p g K t
  let b' := sectionSpaceHomEquiv p g' _ b
  have htb : i ▷ K ≫ t'.val = L ◁ inlC[K] ≫ b'.val := by
    refine (sectionSpaceHomEquiv_restrictTo p i hg t).symm.trans ?_
    rw [sq.w]
    exact sectionSpaceHomEquiv_precomp p g' _ b
  obtain ⟨u₁, u₂, po, hu₁, hu₂⟩ := exists_isPushout_unionProd i (inlC[K])
  let a := po.desc t'.val b'.val htb
  have hs : IsKappaSmall (Subcomplex.unionProd (Subcomplex.range i)
      (Subcomplex.range (inlC[K])) : SSet) κ := by
    have hc {M : SSet.{u}} (hM : IsKappaSmall M κ) : IsKappaSmall (Cone[M]) κ :=
      IsKappaSmall.join (Y := Δ[0]) hκ.aleph0_le hM (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
    have hW : IsKappaSmall W κ := by
      obtain ⟨e, -⟩ := hi
      exact (hc hL).of_mono e.inv
    exact IsKappaSmall.subcomplex
      (diagonalCofinal_hasCardinalLT_nonDegenerate_tensor hκ hW (hc hK)) _
  obtain ⟨c, hc, hcp⟩ := (hi.unionProd hj).exists_lift hs hp a (fst _ _ ≫ g) (by
    apply po.hom_ext
    · rw [po.inl_desc_assoc, t'.property, ← Category.assoc, hu₁, ← Category.assoc,
        whiskerLeft_fst]
      rfl
    · rw [po.inr_desc_assoc, b'.property, ← Category.assoc, hu₂, ← Category.assoc,
        whiskerRight_fst, Category.assoc, hg]) (fun x hx ↦ by
      refine isKappaFiltered_pullback_congr (Category.assoc _ _ _) (hf (x ≫ fst _ _) fun y hy ↦ ?_)
      refine hx (lift y (x ≫ snd _ _) ≫ u₂) ?_
      rw [Category.assoc, hu₂]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, hy]
      · rw [Category.assoc, whiskerRight_snd, lift_snd])
  refine ⟨⟨⟨(sectionSpaceHomEquiv p g _).symm ⟨c, hcp⟩, ?_, ?_⟩⟩⟩
  · apply sectionSpace_hom_ext
    refine (sectionSpaceHomEquiv_precomp p g _ _).trans ?_
    rw [Equiv.apply_symm_apply, ← hu₁, Category.assoc, hc, po.inl_desc]
    rfl
  · apply sectionSpace_hom_ext
    refine (sectionSpaceHomEquiv_restrictTo p i hg _).trans ?_
    rw [Equiv.apply_symm_apply, ← hu₂, Category.assoc, hc, po.inr_desc]⟩

end

end HigherToposTheory
