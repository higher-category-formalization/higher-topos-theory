module

public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.RightExactInitialVertices
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Initial objects in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=453),
April 2017 edition, printed pp. 435–436. We compute a Joyal homotopy pullback by
categorical-fibration replacement. The comparison with any such replacement keeps
both original projections in the factorization equations. The strict case uses the
pullback of right mapping spaces and lifts an equivalence between the images of
chosen initial vertices.
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding IsInitial
open HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial SSet.modelCategoryQuillen
set_option autoImplicit false

universe u

namespace HigherToposTheory

variable {P X B Y : SSet.{u}} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

/-- The comparison from the given square to the strict pullback of the new cospan
over the same base. Its two projections are the original legs followed by the comparison maps. -/
noncomputable def joyalPullbackGap (sq : CommSq a b p q)
    {X' B' : SSet.{u}} {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q) :
    P ⟶ pullback p' q' :=
  pullback.lift (a ≫ i) (b ≫ j) (by rw [Category.assoc, Category.assoc, hi, hj, sq.w])

@[reassoc (attr := simp)]
theorem joyalPullbackGap_fst (sq : CommSq a b p q)
    {X' B' : SSet.{u}} {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q) :
    joyalPullbackGap sq i j hi hj ≫ pullback.fst p' q' = a ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem joyalPullbackGap_snd (sq : CommSq a b p q)
    {X' B' : SSet.{u}} {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q) :
    joyalPullbackGap sq i j hi hj ≫ pullback.snd p' q' = b ≫ j :=
  pullback.lift_snd _ _ _

/-- The Joyal form of the fibrant-cospan test for a homotopy Cartesian square of
quasicategories. Only the first leg of the replacement cospan needs to be a
categorical fibration. The test with both legs replaced is equivalent. -/
structure IsJoyalHomotopyCartesian (a : P ⟶ X) (b : P ⟶ B) (p : X ⟶ Y) (q : B ⟶ Y) :
    Prop extends CommSq a b p q where
  exists_replacement :
    ∃ (X' B' : SSet.{u}) (_ : B'.Quasicategory) (p' : X' ⟶ Y) (q' : B' ⟶ Y)
      (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q),
      categoricalFibrations p' ∧ categoricalEquivalences i ∧ categoricalEquivalences j ∧
        categoricalEquivalences (joyalPullbackGap ⟨w⟩ i j hi hj)

private theorem categoricalEquivalences_gap_iff_of_llp_replacement
    [B.Quasicategory] [Y.Quasicategory] (sq : CommSq a b p q)
    {X₀ X' B' : SSet.{u}} [B'.Quasicategory] {p₀ : X₀ ⟶ Y} {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i₀ : X ⟶ X₀) (i : X ⟶ X') (j : B ⟶ B') (h₀ : i₀ ≫ p₀ = p)
    (hi : i ≫ p' = p) (hj : j ≫ q' = q) (hf₀ : quasicategoryIsofibrations p₀)
    (hf' : quasicategoryIsofibrations p') (hl : quasicategoryIsofibrations.llp i₀)
    (he : categoricalEquivalences i) (he' : categoricalEquivalences j) :
    categoricalEquivalences (joyalPullbackGap sq i₀ (𝟙 B) h₀ (Category.id_comp q)) ↔
      categoricalEquivalences (joyalPullbackGap sq i j hi hj) := by
  let : HasLiftingProperty i₀ p' := hl p' hf'
  let s : CommSq i i₀ p' p₀ := ⟨hi.trans h₀.symm⟩
  have hm : categoricalEquivalences s.lift :=
    categoricalEquivalences.of_precomp i₀ s.lift
      (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ hl).2
      (s.fac_left.symm ▸ he)
  let m : pullback p₀ q ⟶ pullback p' q' :=
    pullback.lift (pullback.fst _ _ ≫ s.lift) (pullback.snd _ _ ≫ j)
      (by rw [Category.assoc, Category.assoc, s.fac_right, hj, pullback.condition])
  have hm' : categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p₀ q).flip
      (IsPullback.of_hasPullback p' q').flip hf₀ hf'
      (by rw [Category.comp_id, hj])
      (by rw [Category.comp_id, s.fac_right]) he' (categoricalEquivalences.id_mem _) hm
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have hcomp : joyalPullbackGap sq i₀ (𝟙 B) h₀ (Category.id_comp q) ≫ m =
      joyalPullbackGap sq i j hi hj := by
    apply pullback.hom_ext
    · simp [m, Category.assoc, s.fac_left]
    · simp [m]
  rw [← hcomp]
  exact ⟨fun h ↦ categoricalEquivalences.comp_mem _ _ h hm',
    fun h ↦ categoricalEquivalences.of_postcomp _ _ hm' h⟩

/-- The comparison to any categorical-fibration replacement detects the Joyal homotopy
Cartesian condition. This also applies when the second leg is replaced by a categorical
fibration, as in HTT Remark A.2.4.5. -/
theorem isJoyalHomotopyCartesian_iff_of_fibrantCospan
    [B.Quasicategory] [Y.Quasicategory] (sq : CommSq a b p q)
    {X' B' : SSet.{u}} [B'.Quasicategory] {p' : X' ⟶ Y} {q' : B' ⟶ Y}
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p) (hj : j ≫ q' = q)
    (hf : categoricalFibrations p') (he : categoricalEquivalences i)
    (he' : categoricalEquivalences j) :
    IsJoyalHomotopyCartesian a b p q ↔
      categoricalEquivalences (joyalPullbackGap sq i j hi hj) := by
  constructor
  · rintro ⟨sq₀, X₁, B₁, hB₁, p₁, q₁, i₁, j₁, hi₁, hj₁, hf₁, he₁, he₁', hgap⟩
    let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations p
    have compare {U V : SSet.{u}} [V.Quasicategory] {r : U ⟶ Y} {t : V ⟶ Y}
        (k : X ⟶ U) (l : B ⟶ V) (hk : k ≫ r = p) (hl : l ≫ t = q)
        (hr : categoricalFibrations r) (ek : categoricalEquivalences k)
        (el : categoricalEquivalences l) := categoricalEquivalences_gap_iff_of_llp_replacement
      sq d.i k l d.fac hk hl d.hp
      ((categoricalFibrations_iff_quasicategoryIsofibrations r).1 hr) d.hi ek el
    exact (compare i j hi hj hf he he').1 ((compare i₁ j₁ hi₁ hj₁ hf₁ he₁ he₁').2 hgap)
  · exact fun h ↦ ⟨sq, X', B', inferInstance, p', q', i, j, hi, hj, hf, he, he', h⟩

/-- A strict pullback along a categorical fibration with a quasicategory at the second
entry of the cospan is Joyal homotopy Cartesian. -/
theorem IsJoyalHomotopyCartesian.of_isPullback [B.Quasicategory]
    (sq : IsPullback a b p q) (hp : categoricalFibrations p) :
    IsJoyalHomotopyCartesian a b p q := by
  let gap := joyalPullbackGap sq.toCommSq (𝟙 X) (𝟙 B) (Category.id_comp p) (Category.id_comp q)
  have eq : gap = sq.isoPullback.hom := pullback.hom_ext (by simp [gap]) (by simp [gap])
  have hgap : categoricalEquivalences gap := by
    rw [eq]
    exact categoricalEquivalences.of_isIso _
  exact ⟨sq.toCommSq, X, B, inferInstance, p, q, 𝟙 _, 𝟙 _, Category.id_comp _,
    Category.id_comp _, hp, categoricalEquivalences.id_mem _, categoricalEquivalences.id_mem _, hgap⟩


private theorem isInitial_iff_of_vertexIso {A : SSet.{u}} [A.Quasicategory] {x y : A _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) : IsInitial A x ↔ IsInitial A y := by
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e

private theorem isInitial_image_iff_of_joyalEquivalence {A D : SSet.{u}}
    [A.Quasicategory] [D.Quasicategory] {f : A ⟶ D} (hf : categoricalEquivalences f)
    (x : A _⦋0⦌) : IsInitial D (f.app (op ⦋0⦌) x) ↔ IsInitial A x := by
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  exact SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf) x

private noncomputable def initialVertexIso {A : SSet.{u}} [A.Quasicategory]
    {x y : A _⦋0⦌} (hx : IsInitial A x) (hy : IsInitial A y) :
    HomotopyCategory.mk x ≅ HomotopyCategory.mk y :=
  (SimplicialMap.IsHInitial.of_isInitial hx).isInitial_homotopyCategory.some.uniqueUpToIso
    (SimplicialMap.IsHInitial.of_isInitial hy).isInitial_homotopyCategory.some

private theorem rlp_of_fibration_between_contractible {A D : SSet.{u}} (f : A ⟶ D)
    [Fibration f] (ha : (monomorphisms SSet.{u}).rlp (terminal.from A))
    (hd : (monomorphisms SSet.{u}).rlp (terminal.from D)) :
    (monomorphisms SSet.{u}).rlp f := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  have hA : IsIso (K.map (terminal.from A)) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms ha)
  have hD : IsIso (K.map (terminal.from D)) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms hd)
  rw [← terminal.comp_from f, K.map_comp] at hA
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map f
    ((isIso_comp_right_iff (K.map f) (K.map (terminal.from D))).1 hA)

private theorem rightMappingSpaceIso_naturality_of_eq {A D : SSet.{u}} (f : A ⟶ D)
    {x y : A _⦋0⦌} {x' y' : D _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    (rightMappingSpaceIso x y).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMapTo f x y hx hy =
      rightMappingSpaceMapOfEq f hx hy ≫ (rightMappingSpaceIso x' y').hom := by
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x' y').injective
  apply Subtype.ext
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv, rightMappingSpaceIso_probe]
  have hsource := rightMappingSpaceIso_probe x y (𝟙 _)
  have htarget := rightMappingSpaceMapOfEq_homEquiv f hx hy (𝟙 _)
  rw [Category.id_comp] at hsource htarget
  exact (congrArg (fun k ↦ k ≫ f) hsource).trans htarget.symm

/-- Right mapping spaces of a strict pullback form a strict pullback, with the common
endpoints identified using the commutativity of the original square. -/
theorem isPullback_rightMappingSpaceMap (sq : IsPullback a b p q) (x z : P _⦋0⦌) :
    IsPullback (rightMappingSpaceMap a x z) (rightMappingSpaceMap b x z)
      (rightMappingSpaceMap p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) z))
      (rightMappingSpaceMapOfEq q
        (congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) x) sq.w.symm)
        (congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) z) sq.w.symm)) :=
  (LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap sq x z).of_iso'
    (rightMappingSpaceIso x z) (rightMappingSpaceIso _ _) (rightMappingSpaceIso _ _)
    (rightMappingSpaceIso _ _) (rightMappingSpaceIso_naturality a x z).symm
    (rightMappingSpaceIso_naturality b x z).symm (rightMappingSpaceIso_naturality p _ _).symm
    (rightMappingSpaceIso_naturality_of_eq q _ _)

private theorem rlp_terminal_from_rightMappingSpace_iff_shared {A : SSet.{u}} (x z : A _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x z)) ↔
      (monomorphisms SSet.{u}).rlp
        (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x z)) :=
  MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (rightMappingSpaceIso x z) (Iso.refl _)
    (terminal.hom_ext _ _))

private theorem rlp_terminal_from_rightMappingSpace {A : SSet.{u}} {x : A _⦋0⦌}
    (hx : IsInitial A x) (z : A _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x z)) := by
  apply (rlp_terminal_from_rightMappingSpace_iff_shared x z).2
  rw [SSet.rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial x z hx

/-- A vertex with initial projections and initial common image is initial in the strict
pullback along an inner fibration. The right mapping-space comparison uses the original legs. -/
theorem isInitial_of_isPullback [P.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (sq : IsPullback a b p q) (x : P _⦋0⦌)
    (hx : IsInitial X (a.app (op ⦋0⦌) x))
    (hb : IsInitial B (b.app (op ⦋0⦌) x))
    (hy : IsInitial Y ((a ≫ p).app (op ⦋0⦌) x)) :
    IsInitial P x := by
  apply (LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace x).2
  intro z
  apply (rlp_terminal_from_rightMappingSpace_iff_shared x z).1
  let r := rightMappingSpaceMap p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) z)
  let : Fibration r := fibration_rightMappingSpaceMap p _ _
  have hright := rlp_of_fibration_between_contractible r
    (rlp_terminal_from_rightMappingSpace hx _) (rlp_terminal_from_rightMappingSpace hy _)
  rw [← terminal.comp_from (rightMappingSpaceMap b x z)]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_rightMappingSpaceMap sq x z) hright)
    (rlp_terminal_from_rightMappingSpace hb _)

private theorem exists_initialVertex_over [X.Quasicategory] [Y.Quasicategory]
    (hp : categoricalFibrations p) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (hx : IsInitial X x) (e : HomotopyCategory.mk (p.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) :
    ∃ x' : X _⦋0⦌, p.app (op ⦋0⦌) x' = y ∧ IsInitial X x' := by
  obtain ⟨interval, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices e
  let s : CommSq (SSet.const x) coherentIso.sourceInclusion p interval := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, h₀]⟩
  let : HasLiftingProperty coherentIso.sourceInclusion p :=
    hp _ ⟨stdSimplex.isTerminalObj₀.mono_from _, coherentIso.categoricalEquivalence_sourceInclusion⟩
  have hx₀ : s.lift.app (op ⦋0⦌) coherentIso.x₀ = x := by
    have h := congrArg SSet.yonedaEquiv s.fac_left
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    simpa only [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const] using h
  have hx₁ : p.app (op ⦋0⦌) (s.lift.app (op ⦋0⦌) coherentIso.x₁) = y :=
    (congrArg (fun f : coherentIso ⟶ Y ↦ f.app (op ⦋0⦌) coherentIso.x₁) s.fac_right).trans h₁
  let edge := (coherentIso.hom.map s.lift).ofEq hx₀ rfl
  have : IsIso (HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨(coherentIso.invStructHom.map s.lift).ofEq rfl⟩
  exact ⟨_, hx₁, (isInitial_iff_of_vertexIso (asIso (HomotopyCategory.homMk edge))).1 hx⟩

/-- HTT Lemma 5.4.5.2. The two original projections jointly detect initiality of each
original vertex, and the original homotopy pullback has an initial object. -/
theorem IsJoyalHomotopyCartesian.initialObjects
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : ∃ x : X _⦋0⦌, IsInitial X x) (hB : ∃ y : B _⦋0⦌, IsInitial B y)
    (hp : PreservesInitialObjects p) (hq : PreservesInitialObjects q) :
    (∀ v : P _⦋0⦌, IsInitial P v ↔
      IsInitial X (a.app (op ⦋0⦌) v) ∧ IsInitial B (b.app (op ⦋0⦌) v)) ∧
      ∃ v : P _⦋0⦌, IsInitial P v := by
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations p
  have hi : categoricalEquivalences d.i :=
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  have hcat : categoricalFibrations d.p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations d.p).2 d.hp
  let : InnerFibration d.p := ((quasicategoryIsofibrations_iff d.p).1 d.hp).1
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  let T := pullback d.p q
  let pb := IsPullback.of_hasPullback d.p q
  let : InnerFibration (pullback.snd d.p q) :=
    ((quasicategoryIsofibrations_iff _).1 (quasicategoryIsofibrations.of_isPullback pb d.hp)).1
  let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd d.p q)
  let gap : P ⟶ T := joyalPullbackGap sq.toCommSq d.i (𝟙 B) d.fac (Category.id_comp q)
  have he : categoricalEquivalences gap :=
    (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq.toCommSq d.i (𝟙 B) d.fac (Category.id_comp q)
      hcat hi (categoricalEquivalences.id_mem _)).1 sq
  have projX : gap ≫ pullback.fst d.p q = a ≫ d.i := by simp [gap]
  have projB : gap ≫ pullback.snd d.p q = b := by simp [gap]
  have projY : gap ≫ pullback.fst d.p q ≫ d.p = a ≫ p := by
    rw [← Category.assoc, projX, Category.assoc, d.fac]
  have detect (v : P _⦋0⦌) (h₁ : IsInitial X (a.app (op ⦋0⦌) v))
      (h₂ : IsInitial B (b.app (op ⦋0⦌) v)) : IsInitial P v := by
    apply (isInitial_image_iff_of_joyalEquivalence he v).1
    apply isInitial_of_isPullback pb
    · change IsInitial d.Z ((gap ≫ pullback.fst d.p q).app (op ⦋0⦌) v)
      rw [projX]
      exact (isInitial_image_iff_of_joyalEquivalence hi _).2 h₁
    · change IsInitial B ((gap ≫ pullback.snd d.p q).app (op ⦋0⦌) v)
      rwa [projB]
    · change IsInitial Y ((gap ≫ (pullback.fst d.p q ≫ d.p)).app (op ⦋0⦌) v)
      rw [projY]
      exact hp _ h₁
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hB
  have hx' := (isInitial_image_iff_of_joyalEquivalence hi x).2 hx
  have hxY : IsInitial Y (d.p.app (op ⦋0⦌) (d.i.app (op ⦋0⦌) x)) := by
    change IsInitial Y ((d.i ≫ d.p).app (op ⦋0⦌) x)
    rw [d.fac]
    exact hp x hx
  obtain ⟨x', hxY', hx'⟩ := exists_initialVertex_over hcat hx' (initialVertexIso hxY (hq y hy))
  obtain ⟨t, htX, htB⟩ := Types.exists_of_isPullback (pb.app (op ⦋0⦌)) x' y hxY'
  let : (mapHomotopyCategory gap).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  obtain ⟨c, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory gap)
    (HomotopyCategory.mk t)
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  have evX := (mapHomotopyCategory (pullback.fst d.p q)).mapIso e
  have evB := (mapHomotopyCategory (pullback.snd d.p q)).mapIso e
  have hvX : IsInitial X (a.app (op ⦋0⦌) v) := by
    apply (isInitial_image_iff_of_joyalEquivalence hi _).1
    have hX' : IsInitial d.Z ((pullback.fst d.p q).app (op ⦋0⦌) t) := htX.symm ▸ hx'
    have h := (isInitial_iff_of_vertexIso evX).2 hX'
    change IsInitial d.Z ((gap ≫ pullback.fst d.p q).app (op ⦋0⦌) v) at h
    rwa [projX] at h
  have hvB : IsInitial B (b.app (op ⦋0⦌) v) := by
    have hB' : IsInitial B ((pullback.snd d.p q).app (op ⦋0⦌) t) := htB.symm ▸ hy
    have h := (isInitial_iff_of_vertexIso evB).2 hB'
    change IsInitial B ((gap ≫ pullback.snd d.p q).app (op ⦋0⦌) v) at h
    rwa [projB] at h
  have hv := detect v hvX hvB
  refine ⟨fun w ↦ ⟨fun hw ↦ ?_, fun ⟨h₁, h₂⟩ ↦ detect w h₁ h₂⟩, ⟨v, hv⟩⟩
  let i := initialVertexIso hv hw
  exact ⟨(isInitial_iff_of_vertexIso ((mapHomotopyCategory a).mapIso i)).1 hvX,
    (isInitial_iff_of_vertexIso ((mapHomotopyCategory b).mapIso i)).1 hvB⟩

end HigherToposTheory
