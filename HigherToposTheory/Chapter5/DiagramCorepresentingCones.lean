module

public import HigherToposTheory.Chapter5.DiagramFilteredConeComparison
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter4.Cofinality
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.CofinalComposition
import all HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredStageUnion
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Corepresenting left fibrations over the original cones

The comparison uses the original undercategory, and its stage diagram uses
the principal lower ideals of a cofinal filtered poset.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial
set_option autoImplicit false

universe u v w

namespace HigherToposTheory

/-- Postcomposition on an undercategory with a prescribed expression for the image diagram. -/
abbrev simplicialUndercategoryPostcompTo {K X Y : SSet.{u}} (f : K ⟶ X) {g : K ⟶ Y}
    (p : X ⟶ Y) (h : f ≫ p = g) : simplicialUndercategory f ⟶ simplicialUndercategory g :=
  simplicialUndercategoryChange f (𝟙 K) p ((Category.id_comp _).trans h)

/-- Postcomposition to a prescribed diagram acts by composing the join extension. -/
theorem simplicialUndercategoryHomEquiv_postcompTo {K X Y T : SSet.{u}}
    (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (h : f ≫ p = g)
    (z : T ⟶ simplicialUndercategory f) :
    (simplicialUndercategoryHomEquiv g T (z ≫ simplicialUndercategoryPostcompTo f p h)).val =
      (simplicialUndercategoryHomEquiv f T z).val ≫ p := by
  subst g
  exact simplicialUndercategoryHomEquiv_postcomp f p z

/-- The undercategory maps project to the original ambient maps. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryPostcompTo_projection {K X Y : SSet.{u}}
    (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (h : f ≫ p = g) :
    simplicialUndercategoryPostcompTo f p h ≫ simplicialUndercategoryProjection g =
      simplicialUndercategoryProjection f ≫ p :=
  simplicialUndercategoryChange_projection f (𝟙 K) p _

section StrictPullbacks

variable {K P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
  {f : K ⟶ P} {fA : K ⟶ A} {fB : K ⟶ B} {fS : K ⟶ S}

/-- A commutative square induces a commutative square of its undercategories. -/
theorem simplicialUndercategoryPostcompTo_commSq (sq : CommSq a b p q)
    (ha : f ≫ a = fA) (hb : f ≫ b = fB) (hp : fA ≫ p = fS) (hq : fB ≫ q = fS) :
    CommSq (simplicialUndercategoryPostcompTo f a ha)
      (simplicialUndercategoryPostcompTo f b hb)
      (simplicialUndercategoryPostcompTo fA p hp)
      (simplicialUndercategoryPostcompTo fB q hq) := by
  refine ⟨?_⟩
  apply (simplicialUndercategoryHomEquiv fS _).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialUndercategoryPostcompTo f a ha),
    ← Category.id_comp (simplicialUndercategoryPostcompTo f b hb)]
  simp only [simplicialUndercategoryHomEquiv_postcompTo]
  simp only [Category.assoc, sq.w]

/-- A strict pullback square induces a strict pullback of the actual undercategories,
with the legs induced by the four given maps. -/
theorem simplicialUndercategoryPostcompTo_isPullback (sq : IsPullback a b p q)
    (ha : f ≫ a = fA) (hb : f ≫ b = fB) (hp : fA ≫ p = fS) (hq : fB ≫ q = fS) :
    IsPullback (simplicialUndercategoryPostcompTo f a ha)
      (simplicialUndercategoryPostcompTo f b hb)
      (simplicialUndercategoryPostcompTo fA p hp)
      (simplicialUndercategoryPostcompTo fB q hq) := by
  let pb := simplicialUndercategoryPostcompTo_commSq sq.toCommSq ha hb hp hq
  let lift (s : PullbackCone (simplicialUndercategoryPostcompTo fA p hp)
      (simplicialUndercategoryPostcompTo fB q hq)) : s.pt ⟶ simplicialUndercategory f := by
    let x := simplicialUndercategoryHomEquiv fA s.pt s.fst
    let y := simplicialUndercategoryHomEquiv fB s.pt s.snd
    have hxy : x.val ≫ p = y.val ≫ q := by
      simpa only [simplicialUndercategoryHomEquiv_postcompTo] using
        congrArg (fun t ↦ (simplicialUndercategoryHomEquiv fS s.pt t).val) s.condition
    refine (simplicialUndercategoryHomEquiv f s.pt).symm ⟨sq.lift x.val y.val hxy, ?_⟩
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, x.property, ha]
    · rw [Category.assoc, sq.lift_snd, y.property, hb]
  refine IsPullback.of_isLimit' pb (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
  · intro s
    apply (simplicialUndercategoryHomEquiv fA s.pt).injective
    apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_postcompTo, lift, Equiv.apply_symm_apply, sq.lift_fst]
  · intro s
    apply (simplicialUndercategoryHomEquiv fB s.pt).injective
    apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_postcompTo, lift, Equiv.apply_symm_apply, sq.lift_snd]
  · intro s m hmA hmB
    apply (simplicialUndercategoryHomEquiv f s.pt).injective
    apply Subtype.ext
    apply sq.hom_ext
    · simpa only [simplicialUndercategoryHomEquiv_postcompTo, lift, Equiv.apply_symm_apply,
        sq.lift_fst] using
        congrArg (fun t ↦ (simplicialUndercategoryHomEquiv fA s.pt t).val) hmA
    · simpa only [simplicialUndercategoryHomEquiv_postcompTo, lift, Equiv.apply_symm_apply,
        sq.lift_snd] using
        congrArg (fun t ↦ (simplicialUndercategoryHomEquiv fB s.pt t).val) hmB

end StrictPullbacks

section MappingDiagrams

variable {C D T : SSet.{u}}

/-- The pullback of the point undercategory along a diagram. Taking the base
to be a right cone gives the left fibration in the proof of HTT 5.4.5.7. -/
abbrev corepresentingLeftFibration (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) : Over T :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection x) c)

theorem isLeftFibration_corepresentingLeftFibration [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibration x c).hom :=
  (isLeftFibration_iff_leftFibrations _).2
    (LeanFormalizations.Quasicategories.leftFibrations.pullback_snd _ _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection x)))

/-- Postcomposition of the point undercategory induces a map of the actual
left fibrations over the same diagram shape. -/
def corepresentingLeftFibrationMap (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    corepresentingLeftFibration x c ⟶ corepresentingLeftFibration y d :=
  Over.homMk
    (pullback.map _ _ _ _ (simplicialUndercategoryPostcompTo x f hx) (𝟙 T) f
      (simplicialUndercategoryPostcompTo_projection x f hx).symm
      (by simpa only [Category.id_comp] using hc))
    (by simp [corepresentingLeftFibration])

@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_fst (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialUndercategoryPostcompTo x f hx := by
  change pullback.map _ _ _ _ _ (𝟙 T) f
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (by simpa only [Category.id_comp] using hc) ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The map of mapping diagrams still lies over the identity on the given base. -/
@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_snd (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫
      (corepresentingLeftFibration y d).hom = (corepresentingLeftFibration x c).hom :=
  Over.w _

/-- Comparing two ambient quasicategories by a categorical equivalence induces
a categorical equivalence of the original pullbacks of the point slices. -/
theorem categoricalEquivalences_corepresentingLeftFibrationMap
    [C.Quasicategory] [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D}
    (hf : categoricalEquivalences f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalEquivalences (corepresentingLeftFibrationMap f hx hc).left := by
  have isofibration {U V : SSet.{u}} {r : U ⟶ V} (hr : IsLeftFibration r) :
      quasicategoryIsofibrations r := by
    let h := (isLeftFibration_iff_leftFibrations r).1 hr
    exact (quasicategoryIsofibrations_iff r).2
      ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource r h⟩
  have hs : categoricalEquivalences (simplicialUndercategoryPostcompTo x f hx) := by
    subst y
    exact categoricalEquivalences_simplicialUndercategoryChange x f hf
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).flip
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection y) d).flip
    (isofibration (isLeftFibration_simplicialUndercategoryProjection x))
    (isofibration (isLeftFibration_simplicialUndercategoryProjection y))
    (hc.trans (Category.id_comp d).symm)
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (categoricalEquivalences.id_mem T) hf hs (by
      rw [Category.comp_id]
      exact corepresentingLeftFibrationMap_snd f hx hc)
    (corepresentingLeftFibrationMap_fst f hx hc)

/-- An inner fibration induces a left fibration on the corepresenting
diagrams over a fixed base. The relative slice comparison is taken with
respect to the inclusion of the empty diagram into the given point. -/
theorem isLeftFibration_corepresentingLeftFibrationMap
    (f : C ⟶ D) [InnerFibration f] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left := by
  let k := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let : Mono k := inferInstanceAs (Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  let U := simplicialUndercategoryProjection (k ≫ x)
  let V := simplicialUndercategoryProjection (k ≫ x ≫ f)
  let : IsIso U := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x)
  let : IsIso V := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x ≫ f)
  let r := simplicialUndercategoryChange (r := k ≫ x ≫ f) (k ≫ x) (𝟙 _) f (by simp)
  let s := simplicialUndercategoryChange (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let m := simplicialUndercategoryRelativeComparison k x f
  let E := corepresentingLeftFibration x c
  let F := corepresentingLeftFibration (x ≫ f) (c ≫ f)
  let g := (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left
  have hr : r ≫ V = U ≫ f := simplicialUndercategoryChange_projection _ _ _ _
  have hs : s ≫ V = simplicialUndercategoryProjection (x ≫ f) := by
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let j : F.left ⟶ pullback r s :=
    pullback.lift (F.hom ≫ c ≫ inv U) (pullback.fst _ _) (by
      apply (cancel_mono V).1
      simp only [Category.assoc, hr, hs, IsIso.inv_hom_id_assoc]
      exact pullback.condition.symm)
  have hu : m ≫ pullback.fst r s ≫ U = simplicialUndercategoryProjection x := by
    change simplicialUndercategoryRelativeComparison k x f ≫ pullback.fst _ _ ≫ U = _
    rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst]
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x) x k (𝟙 _) (by simp)
  have hv : m ≫ pullback.snd r s = simplicialUndercategoryPostcompTo x f rfl :=
    simplicialUndercategoryRelativeComparison_snd k x f
  have hw : CommSq g (pullback.fst _ _) j m := by
    constructor
    apply pullback.hom_ext
    · apply (cancel_mono U).1
      simp only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id,
        Category.comp_id, hu]
      rw [← Category.assoc, show g ≫ F.hom = E.hom from Over.w _, pullback.condition]
      rfl
    · simp only [Category.assoc, j, pullback.lift_snd, g, corepresentingLeftFibrationMap_fst,
        hv]
  let lift (t : PullbackCone j m) : t.pt ⟶ E.left := pullback.lift t.snd (t.fst ≫ F.hom) (by
    have h := congrArg (· ≫ pullback.fst r s ≫ U) t.condition
    simpa only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id, Category.comp_id,
      hu] using h.symm)
  have hpb : IsPullback g (pullback.fst _ _) j m := by
    refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
    · intro t
      apply pullback.hom_ext
      · have h := congrArg (· ≫ pullback.snd r s) t.condition
        simpa only [Category.assoc, j, pullback.lift_snd, hv,
          lift, g, corepresentingLeftFibrationMap_fst, pullback.lift_fst_assoc] using h.symm
      · change lift t ≫ g ≫ F.hom = t.fst ≫ F.hom
        rw [show g ≫ F.hom = E.hom from Over.w _]
        exact pullback.lift_snd _ _ _
    · exact fun t ↦ pullback.lift_fst _ _ _
    · intro t l h₁ h₂
      apply pullback.hom_ext
      · exact h₂.trans (pullback.lift_fst _ _ _).symm
      · change l ≫ E.hom = lift t ≫ E.hom
        rw [show lift t ≫ E.hom = t.fst ≫ F.hom from pullback.lift_snd _ _ _, ← h₁,
          Category.assoc, show g ≫ F.hom = E.hom from Over.w _]
  apply (isLeftFibration_iff_leftFibrations _).2
  exact LeanFormalizations.Quasicategories.leftFibrations.of_isPullback hpb.flip
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison k x f))

private theorem corepresentingLeftFibrationMap_comp {H : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ H} {j : C ⟶ H} (hj : f ≫ g = j)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {z : (Δ[0] : SSet.{u}) ⟶ H} {c : T ⟶ C} {d : T ⟶ D} {e : T ⟶ H}
    (hx : x ≫ f = y) (hy : y ≫ g = z) (hz : x ≫ j = z)
    (hc : c ≫ f = d) (hd : d ≫ g = e) (he : c ≫ j = e) :
    corepresentingLeftFibrationMap f hx hc ≫ corepresentingLeftFibrationMap g hy hd =
      corepresentingLeftFibrationMap j hz he := by
  have h : simplicialUndercategoryPostcompTo x f hx ≫ simplicialUndercategoryPostcompTo y g hy =
      simplicialUndercategoryPostcompTo x j hz := by
    apply (simplicialUndercategoryHomEquiv z _).injective
    apply Subtype.ext
    let l := simplicialUndercategoryPostcompTo x f hx
    let m := simplicialUndercategoryPostcompTo y g hy
    let n := simplicialUndercategoryPostcompTo x j hz
    let e := (simplicialUndercategoryHomEquiv x _ (𝟙 (simplicialUndercategory x))).val
    calc
      _ = (simplicialUndercategoryHomEquiv z _ ((𝟙 _ ≫ l) ≫ m)).val := by
        rw [Category.id_comp]
      _ = (simplicialUndercategoryHomEquiv y _ (𝟙 _ ≫ l)).val ≫ g :=
        simplicialUndercategoryHomEquiv_postcompTo y g hy (𝟙 _ ≫ l)
      _ = (e ≫ f) ≫ g := congrArg (· ≫ g)
        (simplicialUndercategoryHomEquiv_postcompTo x f hx (𝟙 _))
      _ = e ≫ j := by rw [Category.assoc, hj]
      _ = (simplicialUndercategoryHomEquiv z _ (𝟙 _ ≫ n)).val :=
        (simplicialUndercategoryHomEquiv_postcompTo x j hz (𝟙 _)).symm
      _ = _ := by rw [Category.id_comp]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · rw [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst, corepresentingLeftFibrationMap_fst_assoc, h]
  · change (_ ≫ _) ≫ (corepresentingLeftFibration z e).hom =
      _ ≫ (corepresentingLeftFibration z e).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

private theorem quasicategory_corepresentingLeftFibration
    [C.Quasicategory] [T.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    (corepresentingLeftFibration x c).left.Quasicategory := by
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibration x c)
  let : InnerFibration (corepresentingLeftFibration x c).hom :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩
  exact quasicategory_of_innerFibration (corepresentingLeftFibration x c).hom

private theorem categoricalFibrations_corepresentingLeftFibrationMap
    [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D} (hf : categoricalFibrations f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalFibrations (corepresentingLeftFibrationMap f hx hc).left := by
  subst y d
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1
    (categoricalFibrations_le_quasicategoryIsofibrations f hf)).1
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibrationMap f x c)
  let : (corepresentingLeftFibration (x ≫ f) (c ≫ f)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  apply (categoricalFibrations_iff_quasicategoryIsofibrations _).2
  exact (quasicategoryIsofibrations_iff _).2
    ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource _ h⟩

end MappingDiagrams

section MappingSquare

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B}
  {p : A ⟶ S} {q : B ⟶ S} {κ : Cardinal.{v}}
variable {T : SSet.{u}}
  {x : (Δ[0] : SSet.{u}) ⟶ P} {xA : (Δ[0] : SSet.{u}) ⟶ A}
  {xB : (Δ[0] : SSet.{u}) ⟶ B} {xS : (Δ[0] : SSet.{u}) ⟶ S}
  {c : T ⟶ P} {cA : T ⟶ A} {cB : T ⟶ B} {cS : T ⟶ S}
  (ha : x ≫ a = xA) (hb : x ≫ b = xB) (hp : xA ≫ p = xS) (hq : xB ≫ q = xS)
  (ca : c ≫ a = cA) (cb : c ≫ b = cB) (cp : cA ≫ p = cS) (cq : cB ≫ q = cS)

include ha hb hp hq ca cb cp cq in
/-- The mapping diagrams on the four images of the given vertex and diagram
form a square, with the maps induced by the given ambient square. -/
theorem corepresentingLeftFibration_commSq (sq : CommSq a b p q) :
    CommSq (corepresentingLeftFibrationMap a ha ca) (corepresentingLeftFibrationMap b hb cb)
      (corepresentingLeftFibrationMap p hp cp) (corepresentingLeftFibrationMap q hq cq) := by
  refine ⟨Over.OverMorphism.ext ?_⟩
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · simpa only [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst_assoc] using
      congrArg (pullback.fst (simplicialUndercategoryProjection x) c ≫ ·)
        (simplicialUndercategoryPostcompTo_commSq sq ha hb hp hq).w
  · change (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom =
      (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

include ha hb hp hq ca cb cp cq in
/-- On a strict pullback, the actual corepresenting left fibrations form a
strict pullback. This applies to the cone itself and to each of its restrictions. -/
theorem corepresentingLeftFibration_isPullback (sq : IsPullback a b p q) :
    IsPullback (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  let U := simplicialUndercategoryPostcompTo_isPullback sq ha hb hp hq
  let A' := corepresentingLeftFibration xA cA
  let B' := corepresentingLeftFibration xB cB
  let p' := (corepresentingLeftFibrationMap p hp cp).left
  let q' := (corepresentingLeftFibrationMap q hq cq).left
  let s := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq sq.toCommSq
  let w := CommSq.mk (congrArg Over.Hom.left s.w)
  have fstEq (t : PullbackCone p' q') :
      (t.fst ≫ pullback.fst (simplicialUndercategoryProjection xA) cA) ≫
          simplicialUndercategoryPostcompTo xA p hp =
        (t.snd ≫ pullback.fst (simplicialUndercategoryProjection xB) cB) ≫
          simplicialUndercategoryPostcompTo xB q hq := by
    simpa only [p', q', Category.assoc, corepresentingLeftFibrationMap_fst] using
      congrArg (· ≫ pullback.fst (simplicialUndercategoryProjection xS) cS) t.condition
  have sndEq (t : PullbackCone p' q') : t.fst ≫ A'.hom = t.snd ≫ B'.hom := by
    simpa only [p', q', A', B', Category.assoc, corepresentingLeftFibrationMap_snd] using
      congrArg (· ≫ (corepresentingLeftFibration xS cS).hom) t.condition
  let sliceLift (t : PullbackCone p' q') :=
    U.lift (t.fst ≫ pullback.fst _ _) (t.snd ≫ pullback.fst _ _) (fstEq t)
  have liftBase (t : PullbackCone p' q') :
      sliceLift t ≫ simplicialUndercategoryProjection x = t.fst ≫ (A'.hom ≫ c) := by
    apply sq.hom_ext
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x a ha,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x a ha =
          t.fst ≫ pullback.fst _ _ from U.lift_fst _ _ _]
      simp only [Category.assoc, ca, pullback.condition]
      rfl
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x b hb,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x b hb =
          t.snd ≫ pullback.fst _ _ from U.lift_snd _ _ _]
      simp only [Category.assoc, cb, pullback.condition]
      exact congrArg (· ≫ cB) (sndEq t).symm
  let lift (t : PullbackCone p' q') :=
    pullback.lift (sliceLift t) (t.fst ≫ A'.hom) ((liftBase t).trans (Category.assoc _ _ _).symm)
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xA cA).hom = _
      rw [corepresentingLeftFibrationMap_snd]
      exact pullback.lift_snd _ _ _
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xB cB).hom = _
      rw [corepresentingLeftFibrationMap_snd, show lift t ≫ (corepresentingLeftFibration x c).hom =
        t.fst ≫ A'.hom from pullback.lift_snd _ _ _]
      exact sndEq t
  · intro t m hma hmb
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply U.hom_ext
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst a ha ca, ← Category.assoc, hma]
        exact (U.lift_fst _ _ _).symm
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst b hb cb, ← Category.assoc, hmb]
        exact (U.lift_snd _ _ _).symm
    · change m ≫ (corepresentingLeftFibration x c).hom = lift t ≫ _
      calc
        _ = (m ≫ (corepresentingLeftFibrationMap a ha ca).left) ≫ A'.hom := by
          rw [Category.assoc, corepresentingLeftFibrationMap_snd]
        _ = t.fst ≫ A'.hom := congrArg (· ≫ A'.hom) hma
        _ = _ := (pullback.lift_snd _ _ _).symm


end MappingSquare
section CorepresentingConeComparison

variable {K C D : SSet.{u}}

/-- The inclusion of the total space over the diagram into the total space
over the original cone of the corepresenting left fibration. -/
def corepresentingConeComparison (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) :
    (Over.map (simplicialRightConeDiagram.app K)).obj
      ((Over.pullback (simplicialRightConeDiagram.app K)).obj (corepresentingLeftFibration x c))
        ⟶ corepresentingLeftFibration x c :=
  (Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
    (corepresentingLeftFibration x c)

/-- The colimit comparison retains the actual map induced by postcomposition
of the point and of the cone. -/
theorem corepresentingConeComparison_naturality (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : simplicialRightCone K ⟶ C} {d : simplicialRightCone K ⟶ D}
    (hx : x ≫ f = y) (hc : c ≫ f = d) :
    ((Over.pullback (simplicialRightConeDiagram.app K)).map
        (corepresentingLeftFibrationMap f hx hc)).left ≫ (corepresentingConeComparison y d).left =
      (corepresentingConeComparison x c).left ≫ (corepresentingLeftFibrationMap f hx hc).left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.naturality _)

/-- Cofinal reindexing preserves and detects the geometric test on the same
corepresenting cone. Both maps in the reindexing square are induced by
restriction of the actual point undercategory. -/
theorem geometric_corepresentingConeComparison_iff_cofinal_restriction
    {L : SSet.{u}} [C.Quasicategory] {i : L ⟶ K} (hi : IsCofinal i)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left ↔
      simplicialGeometricWeakEquivalences
        (corepresentingConeComparison x (simplicialRightConeFunctor.map i ≫ c)).left := by
  let p := simplicialUndercategoryProjection x
  let r := simplicialRightConeFunctor.map i
  let a₀ := simplicialRightConeDiagram.app L
  let b₀ := simplicialRightConeDiagram.app K
  let F := Over.pullback p
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have mapWeak {U V : Over C} (f : U ⟶ V) (hf : IsCofinal f.left) : W (F.map f).left := by
    have hproj := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst V.hom p
      ((isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection x))
    exact simplicialGeometricWeakEquivalences_of_isCofinal
      (hf.of_isPullback_isSmooth (isPullback_overPullbackMap p f).flip
        (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj)))
  have h : i ≫ b₀ = a₀ ≫ r := simplicialRightConeDiagram.naturality i
  let top : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (r ≫ c) := Over.homMk a₀ rfl
  let bottom : Over.mk (b₀ ≫ c) ⟶ Over.mk c := Over.homMk b₀ rfl
  let left : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (b₀ ≫ c) :=
    Over.homMk i ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) h).trans (Category.assoc _ _ _)))
  let right : Over.mk (r ≫ c) ⟶ Over.mk c := Over.homMk r rfl
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun (f : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk c) ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c)
    (simplicialRightConeDiagram.app K)) ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (r ≫ c)) (simplicialRightConeDiagram.app L))
  rw [geometric_rightConePullbackBaseInclusion_iff p c,
    geometric_rightConePullbackBaseInclusion_iff p (r ≫ c)]
  change W (F.map bottom).left ↔ W (F.map top).left
  calc
    _ ↔ W ((F.map left).left ≫ (F.map bottom).left) :=
      (W.precomp_iff _ _ (mapWeak left hi)).symm
    _ ↔ W ((F.map top).left ≫ (F.map right).left) := by rw [hF]
    _ ↔ _ := W.postcomp_iff _ _ (mapWeak right (isCofinal_simplicialRightCone_map i))

end CorepresentingConeComparison


end HigherToposTheory
end

public noncomputable section

namespace HigherToposTheory

open CategoryTheory Limits MorphismProperty SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)
open CompactDiagramComparison
open scoped Simplicial SSet.modelCategoryQuillen
set_option autoImplicit false

universe u v
attribute [local instance] simplicialGeometricModelCategory

namespace CorepresentingStages

variable {J : Type u} [PartialOrder J]

abbrev lowerIncl (j : J) : Set.Iic j ⥤ J :=
  (show Monotone (fun k : Set.Iic j ↦ k.val) from fun _ _ h ↦ h).functor

abbrev lowerMap {i j : J} (f : i ⟶ j) : Set.Iic i ⥤ Set.Iic j :=
  (show Monotone (fun k : Set.Iic i ↦ (⟨k.val, k.property.trans (leOfHom f)⟩ : Set.Iic j))
    from fun _ _ h ↦ h).functor

abbrev lowerStage (j : J) : Over (nerve J) :=
  Over.mk (nerveMap (lowerIncl j))

abbrev lowerStages (J : Type u) [PartialOrder J] : J ⥤ Over (nerve J) where
  obj := lowerStage
  map f := Over.homMk (nerveMap (lowerMap f)) rfl
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

private def lowerCocone (J : Type u) [PartialOrder J] : Cocone (lowerStages J) where
  pt := Over.mk (𝟙 (nerve J))
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) (Category.comp_id _)
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def lowerIsColimit [CategoryTheory.IsFiltered J] : IsColimit (lowerCocone J) := by
  apply isColimitOfReflects (Over.forget _)
  apply evaluationJointlyReflectsColimits
  intro n
  apply Types.FilteredColimit.isColimitOf'
  · intro σ
    let top := Fin.last n.unop.len
    let τ : (nerve (Set.Iic (σ.obj top))).obj n :=
      (show Monotone (fun k : Fin (n.unop.len + 1) ↦
        (⟨σ.obj k, leOfHom (σ.map (homOfLE (Fin.le_last k)))⟩ : Set.Iic (σ.obj top)))
        from fun _ _ h ↦ leOfHom (σ.map (homOfLE h))).functor
    refine ⟨σ.obj top, τ, ?_⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
  · intro i σ τ eq
    refine ⟨i, 𝟙 i, ?_⟩
    simp only [CategoryTheory.Functor.map_id, CategoryTheory.types_id_apply]
    let k := LeanFormalizations.Quasicategories.nerveSubsetInclusion (Set.Iic i)
    have hi : Mono (k.app n) := (NatTrans.mono_iff_mono_app k).1 (by dsimp [k]; infer_instance) n
    exact (mono_iff_injective (k.app n)).1 hi eq

variable {T : SSet.{u}} (r : nerve J ⟶ T)

private abbrev stageCocone : Cocone (lowerStages J ⋙ Over.map r) where
  pt := Over.mk r
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) rfl
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def stageIsColimit [CategoryTheory.IsFiltered J] : IsColimit (stageCocone r) := by
  refine (isColimitOfPreserves (Over.map r) (lowerIsColimit (J := J))).ofIsoColimit ?_
  refine Cocone.ext (Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ r = 𝟙 _ ≫ r
    rfl)) (fun j ↦ ?_)
  apply Over.OverMorphism.ext
  change nerveMap (lowerIncl j) ≫ 𝟙 _ = nerveMap (lowerIncl j)
  exact Category.comp_id _

abbrev stages : WithTerminal J ⥤ Over T :=
  WithTerminal.lift (lowerStages J ⋙ Over.map r)
    (Z := Over.mk (𝟙 T))
    (fun j ↦ Over.homMk (nerveMap (lowerIncl j) ≫ r) (Category.comp_id _))
    (fun i j f ↦ by
      apply Over.OverMorphism.ext
      change nerveMap (lowerMap f) ≫ (nerveMap (lowerIncl j) ≫ r) =
        nerveMap (lowerIncl i) ≫ r
      rw [← Category.assoc]
      rfl)

/-- A strict diagram from the total spaces of the restrictions to the principal
lower ideals. At the added terminal object it uses the entire original cone. -/
abbrev strictCone (E : Over T) : WithTerminal J ⥤ SSet.{u} :=
  stages r ⋙ Over.pullback E.hom ⋙ Over.forget E.left

private abbrev stageTotal (U E : Over T) : SSet.{u} := pullback U.hom E.hom

private def stageMap (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageTotal U E ⟶ stageTotal U E' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by simp only [Category.assoc, CategoryTheory.Over.w, pullback.condition])

@[reassoc (attr := simp)]
private theorem stageMap_fst (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem stageMap_snd (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f.left := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_fst (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_snd (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _

/-- Postcomposition on each stage is the pullback of the specified map over
the original cone. -/
def strictConeMap {E E' : Over T} (f : E ⟶ E') : strictCone r E ⟶ strictCone r E' where
  app j := stageMap ((stages r).obj j) f
  naturality i j g := by
    change ((Over.pullback E.hom).map ((stages r).map g)).left ≫ _ =
      _ ≫ ((Over.pullback E'.hom).map ((stages r).map g)).left
    apply pullback.hom_ext <;> simp

private theorem strictConeMap_comp {E E' E'' : Over T} (f : E ⟶ E') (g : E' ⟶ E'') :
    strictConeMap r (f ≫ g) = strictConeMap r f ≫ strictConeMap r g := by
  ext j : 2
  apply pullback.hom_ext
  · change stageMap _ (f ≫ g) ≫ pullback.fst _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp
  · change stageMap _ (f ≫ g) ≫ pullback.snd _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp

variable [CategoryTheory.IsFiltered J]

private abbrev stagePullback (E : Over T) :=
  Over.pullback E.hom ⋙ Over.forget E.left

private def stageTotalCocone (E : Over T) : Cocone (WithTerminal.incl ⋙ strictCone r E) :=
  (stagePullback E).mapCocone (stageCocone r)

private def stageTotalIsColimit (E : Over T) : IsColimit (stageTotalCocone r E) := by
  let : (Over.pullback E.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint E.hom
  exact isColimitOfPreserves (stagePullback E) (stageIsColimit r)

/-- The colimit of the stages over the original diagram is its actual
base restriction. -/
def base (E : Over T) :
    colimit (WithTerminal.incl ⋙ strictCone r E) ≅ pullback E.hom r :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (stageTotalIsColimit r E) ≪≫ pullbackSymmetry r E.hom

@[reassoc]
private theorem base_ι (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom =
      ((Over.pullback E.hom).map ((stageCocone r).ι.app j)).left ≫
        (pullbackSymmetry r E.hom).hom :=
  (colimit.isColimit (WithTerminal.incl ⋙ strictCone r E)).comp_coconePointUniqueUpToIso_hom_assoc
    (stageTotalIsColimit r E) j _

@[reassoc]
private theorem base_ι_fst (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom ≫
      pullback.fst E.hom r = pullback.snd (nerveMap (lowerIncl j) ≫ r) E.hom := by
  rw [base_ι_assoc r E j, pullbackSymmetry_hom_comp_fst]
  exact pullback.lift_snd _ _ _

@[reassoc]
private theorem base_ι_snd (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom ≫
      pullback.snd E.hom r = pullback.fst (nerveMap (lowerIncl j) ≫ r) E.hom ≫
        nerveMap (lowerIncl j) := by
  rw [base_ι_assoc r E j, pullbackSymmetry_hom_comp_snd]
  exact pullback.lift_fst _ _ _

/-- The stage at the new terminal object is isomorphic to the total space of
the original fibration. -/
abbrev apex (E : Over T) : (strictCone r E).obj WithTerminal.star ≅ E.left :=
  let : IsIso (pullback.snd (𝟙 T) E.hom) :=
    (IsPullback.of_hasPullback (𝟙 T) E.hom).isIso_snd_of_isIso
  @asIso _ _ _ _ (pullback.snd (𝟙 T) E.hom) this

/-- The two isomorphisms identify the strict colimit map with the actual
base-to-cone map, including its direction and both endpoints. -/
theorem comparison (E : Over T) :
    withTerminalComparison (strictCone r E) ≫ (apex r E).hom =
      (base r E).hom ≫ pullback.fst E.hom r := by
  apply colimit.hom_ext
  intro j
  rw [ι_withTerminalComparison_assoc, base_ι_fst r E j]
  exact pullback.lift_snd _ _ _

omit [CategoryTheory.IsFiltered J] in
@[reassoc (attr := simp)]
private theorem restrictMap_fst {E E' : Over T} (f : E ⟶ E') :
    ((Over.pullback r).map f).left ≫ pullback.fst E'.hom r =
      pullback.fst E.hom r ≫ f.left := pullback.lift_fst _ _ _

omit [CategoryTheory.IsFiltered J] in
@[reassoc (attr := simp)]
private theorem restrictMap_snd {E E' : Over T} (f : E ⟶ E') :
    ((Over.pullback r).map f).left ≫ pullback.snd E'.hom r =
      pullback.snd E.hom r := pullback.lift_snd _ _ _

/-- Both identifications are natural in the specified map of original left
fibrations. -/
theorem comparison_naturality {E E' : Over T} (f : E ⟶ E') :
    colimMap (Functor.whiskerLeft WithTerminal.incl (strictConeMap r f)) ≫ (base r E').hom =
      (base r E).hom ≫ ((Over.pullback r).map f).left ∧
    (strictConeMap r f).app WithTerminal.star ≫ (apex r E').hom =
      (apex r E).hom ≫ f.left := by
  constructor
  · apply colimit.hom_ext
    intro j
    rw [ι_colimMap_assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, restrictMap_fst, base_ι_fst_assoc r E j, base_ι_fst r E' j]
      exact stageMap_snd ((stages r).obj (WithTerminal.of j)) f
    · simp only [Category.assoc, restrictMap_snd, base_ι_snd r E j, base_ι_snd r E' j]
      exact stageMap_fst_assoc ((stages r).obj (WithTerminal.of j)) f _
  · exact stageMap_snd ((stages r).obj WithTerminal.star) f

/-- The projective test computes the geometric weak equivalence on the same
base-to-cone inclusion. -/
theorem withTerminalComparison_iff_baseInclusion (E : Over T) :
    simplicialGeometricWeakEquivalences (withTerminalComparison (strictCone r E)) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W _ ↔ W _
  rw [← W.postcomp_iff _ _ (W.of_isIso (apex r E).hom), comparison]
  exact W.precomp_iff _ _ (W.of_isIso (base r E).hom)
section FiberComparison

variable {C D : SSet.{u}}

private def restrictFiber (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    (corepresentingLeftFibration x (t ≫ c)).left ⟶ (corepresentingLeftFibration x c).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t) (by
    rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
private theorem restrictFiber_fst (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    restrictFiber x c t ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem restrictFiber_snd (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    restrictFiber x c t ≫ (corepresentingLeftFibration x c).hom =
      (corepresentingLeftFibration x (t ≫ c)).hom ≫ t := pullback.lift_snd _ _ _

private theorem fiberIsPullback (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (t : Δ[0] ⟶ T) :
    IsPullback (corepresentingLeftFibration x (t ≫ c)).hom (restrictFiber x c t)
      t (corepresentingLeftFibration x c).hom := by
  apply IsPullback.of_bot _ (restrictFiber_snd x c t).symm
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).flip
  rw [restrictFiber_fst]
  exact (IsPullback.of_hasPullback _ _).flip

/-- The original fiber maps to the stage along an actual vertex of that
stage. Its projections are the vertex and the restriction map to the
original total space. -/
private def fiberToStage (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    (corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).left ⟶
      stageTotal U (corepresentingLeftFibration x c) :=
  pullback.lift ((corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).hom ≫ v₀)
    (restrictFiber x c (v₀ ≫ U.hom))
    ((Category.assoc _ v₀ U.hom).trans (restrictFiber_snd x c (v₀ ≫ U.hom)).symm)

private theorem fiberToStage_weak [C.Quasicategory]
    (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left)
    (hv₀ : IsCofinal v₀) (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    simplicialGeometricWeakEquivalences (fiberToStage U v₀ x c) := by
  let E := corepresentingLeftFibration x c
  let i : Over.mk (v₀ ≫ U.hom) ⟶ U := Over.homMk v₀ rfl
  have hE := (isLeftFibration_iff_leftFibrations E.hom).1
    (isLeftFibration_corepresentingLeftFibration x c)
  have hproj := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst U.hom E.hom hE
  have h := hv₀.of_isPullback_isSmooth (isPullback_overPullbackMap E.hom i).flip
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj))
  have heq : fiberToStage U v₀ x c =
      (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback.hom ≫
        ((Over.pullback E.hom).map i).left := by
    let e := (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback
    apply pullback.hom_ext
    · calc
        _ = (corepresentingLeftFibration x ((v₀ ≫ U.hom) ≫ c)).hom ≫ v₀ :=
          pullback.lift_fst _ _ _
        _ = (e.hom ≫ pullback.fst _ _) ≫ i.left :=
          congrArg (· ≫ v₀) (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback_hom_fst.symm
        _ = _ := by
          simp only [Category.assoc]
          congr 1
          exact (pullback.lift_fst _ _ _).symm
    · calc
        _ = restrictFiber x c (v₀ ≫ U.hom) := pullback.lift_snd _ _ _
        _ = e.hom ≫ pullback.snd _ _ :=
          (fiberIsPullback x c (v₀ ≫ U.hom)).isoPullback_hom_snd.symm
        _ = _ := by
          simp only [Category.assoc]
          congr 1
          exact (pullback.lift_snd _ _ _).symm
  rw [heq]
  apply simplicialGeometricWeakEquivalences_of_isCofinal
  exact (isCofinal_of_isIso _).comp h

private theorem restrictFiber_naturality
    (t : (Δ[0] : SSet.{u}) ⟶ T) (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx (by rw [Category.assoc, hc] :
      (t ≫ c) ≫ f = t ≫ d)).left ≫ restrictFiber y d t =
      restrictFiber x c t ≫ (corepresentingLeftFibrationMap f hx hc).left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, restrictFiber_fst, restrictFiber_fst_assoc,
      corepresentingLeftFibrationMap_fst]
  · change _ ≫ _ ≫ (corepresentingLeftFibration y d).hom =
      _ ≫ _ ≫ (corepresentingLeftFibration y d).hom
    simp only [restrictFiber_snd, corepresentingLeftFibrationMap_snd,
      corepresentingLeftFibrationMap_snd_assoc]

/-- The fiber-to-stage comparison commutes with the actual map induced by
postcomposition. -/
private theorem fiberToStage_naturality
    (U : Over T) (v₀ : (Δ[0] : SSet.{u}) ⟶ U.left) (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx (by rw [Category.assoc, hc] :
      ((v₀ ≫ U.hom) ≫ c) ≫ f = (v₀ ≫ U.hom) ≫ d)).left ≫ fiberToStage U v₀ y d =
      fiberToStage U v₀ x c ≫ stageMap U (corepresentingLeftFibrationMap f hx hc) := by
  apply pullback.hom_ext
  · simp only [fiberToStage, Category.assoc, pullback.lift_fst, stageMap_fst,
      corepresentingLeftFibrationMap_snd_assoc]
  · simpa only [fiberToStage, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, stageMap_snd] using
        restrictFiber_naturality (v₀ ≫ U.hom) f hx hc

end FiberComparison

omit [CategoryTheory.IsFiltered J] in
/-- The exact four stage maps form a strict commutative square. -/
theorem strictConeSquare {E₀ E₁ E₂ E₃ : Over T}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : CommSq a b p q) :
    CommSq (strictConeMap r a) (strictConeMap r b) (strictConeMap r p) (strictConeMap r q) :=
  ⟨by rw [← strictConeMap_comp, ← strictConeMap_comp, sq.w]⟩

private theorem isHomotopyPullback_of_weakComparison
    {P A B S P' A' B' S' : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    {a' : P' ⟶ A'} {b' : P' ⟶ B'} {p' : A' ⟶ S'} {q' : B' ⟶ S'}
    {iP : P ⟶ P'} {iA : A ⟶ A'} {iB : B ⟶ B'} {iS : S ⟶ S'}
    (sq : CommSq a b p q) (sq' : CommSq a' b' p' q')
    (ea : a ≫ iA = iP ≫ a') (eb : b ≫ iB = iP ≫ b')
    (ep : p ≫ iS = iA ≫ p') (eq : q ≫ iS = iB ≫ q')
    (hP : simplicialGeometricWeakEquivalences iP) (hA : simplicialGeometricWeakEquivalences iA)
    (hB : simplicialGeometricWeakEquivalences iB) (hS : simplicialGeometricWeakEquivalences iS)
    (h : IsHomotopyPullback sq) : IsHomotopyPullback sq' := by
  let R := FibrantCospanResolution.ofCospan p' q'
  let R₀ : FibrantCospanResolution p q :=
    { base := R.base
      left := R.left
      right := R.right
      f := R.f
      g := R.g
      k := iS ≫ R.k
      i := iA ≫ R.i
      j := iB ≫ R.j
      i_f := by rw [Category.assoc, R.i_f, ← Category.assoc, ← ep, Category.assoc]
      j_g := by rw [Category.assoc, R.j_g, ← Category.assoc, ← eq, Category.assoc]
      fibrant_base := R.fibrant_base
      fibration_f := R.fibration_f
      fibration_g := R.fibration_g
      weakEquivalence_k := by
        let := R.weakEquivalence_k
        let : WeakEquivalence iS := (weakEquivalence_iff _).2 hS
        infer_instance
      weakEquivalence_i := by
        let := R.weakEquivalence_i
        let : WeakEquivalence iA := (weakEquivalence_iff _).2 hA
        infer_instance
      weakEquivalence_j := by
        let := R.weakEquivalence_j
        let : WeakEquivalence iB := (weakEquivalence_iff _).2 hB
        infer_instance }
  have e : iP ≫ R.comparison sq' = R₀.comparison sq := by
    apply pullback.hom_ext
    · change (iP ≫ R.comparison sq') ≫ pullback.fst R.f R.g =
        R₀.comparison sq ≫ pullback.fst R₀.f R₀.g
      rw [Category.assoc, R.comparison_fst, R₀.comparison_fst]
      simpa only [R₀, Category.assoc] using (ea =≫ R.i).symm
    · change (iP ≫ R.comparison sq') ≫ pullback.snd R.f R.g =
        R₀.comparison sq ≫ pullback.snd R₀.f R₀.g
      rw [Category.assoc, R.comparison_snd, R₀.comparison_snd]
      simpa only [R₀, Category.assoc] using (eb =≫ R.j).symm
  let : WeakEquivalence iP := (weakEquivalence_iff _).2 hP
  let : WeakEquivalence (iP ≫ R.comparison sq') := e ▸ (isHomotopyPullback_iff sq R₀).1 h
  exact (isHomotopyPullback_iff sq' R).2 (weakEquivalence_of_precomp iP _)

abbrev coneBase (J : Type u) [PartialOrder J] :=
  simplicialRightConeDiagram.app (nerve J)

private def stageVertex (j : WithTerminal J) :
    (Δ[0] : SSet.{u}) ⟶ ((stages (coneBase J)).obj j).left :=
  match j with
  | .of i => SSet.const (nerveEquiv.symm (⊤ : Set.Iic i))
  | .star => simplicialRightConePoint.app (nerve J)

omit [CategoryTheory.IsFiltered J] in
private theorem stageVertex_cofinal (j : WithTerminal J) :
    IsCofinal (stageVertex j) := by
  cases j with
  | of i =>
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (⊤ : Set.Iic i)).2
        ⟨Limits.isTerminalTop⟩).rightAnodyneExtensions_point)
  | star =>
    let e := OrdinaryRightCone.nerveIso J
    rw [show stageVertex (WithTerminal.star (C := J)) =
      SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex J)) ≫ e.hom from
      (OrdinaryRightCone.nerveIso_hom_apex J).symm]
    apply IsCofinal.comp _ (isCofinal_of_isIso e.hom)
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (OrdinaryRightCone.apex J)).2
        ⟨OrdinaryRightCone.apexIsTerminal J⟩).rightAnodyneExtensions_point)

section StrictKan

open LeanFormalizations.Quasicategories
  (filteredColimitKanReplacement filteredColimitKanReplacementUnit
   kanComplex_filteredColimitKanReplacement anodyneExtensions_filteredColimitKanReplacementUnit)

/-- A Kan-valued strict model of the stage diagram. The same replacement
functor is applied to all four stage diagrams and all four original maps. -/
abbrev strictKanCone (E : Over T) : WithTerminal J ⥤ SSet.{u} :=
  strictCone r E ⋙ filteredColimitKanReplacement

omit [CategoryTheory.IsFiltered J] in
theorem kanComplex_strictKanCone_obj (E : Over T) (j : WithTerminal J) :
    ((strictKanCone r E).obj j).KanComplex :=
  kanComplex_filteredColimitKanReplacement _

private theorem kanUnit_weak (Z : SSet.{u}) :
    simplicialGeometricWeakEquivalences (filteredColimitKanReplacementUnit.app Z) :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (anodyneExtensions_filteredColimitKanReplacementUnit Z)

/-- The strict comparison of the Kan-valued model agrees with the actual
base inclusion via the natural unit and the stage identifications. -/
theorem strictKanComparison_iff (E : Over T) :
    simplicialGeometricWeakEquivalences (withTerminalComparison (strictKanCone r E)) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) :=
    (withTerminalComparison_weakEquivalence_iff
      (Functor.whiskerLeft (strictCone r E) filteredColimitKanReplacementUnit)
      (fun j ↦ kanUnit_weak ((strictCone r E).obj j))).symm.trans
      (withTerminalComparison_iff_baseInclusion r E)

end StrictKan
end CorepresentingStages

variable {κ : Cardinal.{v}}

/-- An ordinarily filtered poset suffices to compute the comparison after
starting with the given `κ`-filtered cone. This also allows the cardinal
universe to differ from the simplicial universe. -/
private theorem exists_cofinal_poset_for_corepresenting_comparison {K : SSet.{u}}
    (hK : IsKappaFiltered K κ) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : CategoryTheory.IsFiltered J)
      (i : nerve J ⟶ K), IsCofinal i := by
  have hω : HigherToposTheory.IsFiltered K := (isFiltered_iff K).2
    ⟨hK.1, fun {L} hL f ↦ by
      let : L.Finite := hL
      exact hK.2.2 (hasCardinalLT_of_finite L.N κ hK.2.1.aleph0_le) f⟩
  obtain ⟨J, hJ, i, hf, hi⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := ULift.{u} ℕ) hω (by simp)
  exact ⟨J, hJ, isFiltered_poset_of_isKappaFiltered_nerve hf, i, hi⟩

end HigherToposTheory
end
