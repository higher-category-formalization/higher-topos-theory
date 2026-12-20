module

public import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.MinimalQuasicategoryIsomorphisms
import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter5.SmallInnerHornMaps
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter2.CartesianOvercategories
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Essential smallness of the total space of a Cartesian fibration

HTT Proposition 5.4.1.4 (April 9, 2017, printed p. 421,
[PDF p. 439](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=439)).

First pull back along the given small base model. The relative minimal
model remains Cartesian. Each of its actual strict fibers is isomorphic
to the minimal model of a small model of that fiber, so its fibers are
small without having to bound all simplices of the total space. Start from
the union of these fibers and close it under relative inner horn fillers,
Cartesian lifts, and the last-horn tests for those edges. The resulting
small subfibration has the same strict fibers as the relative minimal
model, and its inclusion preserves Cartesian edges.
-/

public section

open CategoryTheory Limits SSet Opposite MonoidalCategory
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private theorem smallDegree {K : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hK : IsKappaSmall K κ) (n : ℕ) : HasCardinalLT (K _⦋n⦌) κ := by
  have hPresentation : HasCardinalLT (Σ x : K.N, ⦋n⦌ ⟶ ⦋x.dim⦌) κ :=
    hasCardinalLT_sigma _ κ hK fun _ ↦
      hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
  refine hPresentation.of_surjective (fun ⟨x, f⟩ ↦ K.map f.op x.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem smallMapsFromFinite {K X : SSet.{u}} [K.Finite]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hX : IsKappaSmall X κ) : HasCardinalLT (K ⟶ X) κ := by
  classical
  let e : K.N ≃ Fin (Nat.card K.N) := Finite.equivFin _
  have hNat : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  have hD := hasCardinalLT_sigma (fun n ↦ X _⦋n⦌) κ hNat (smallDegree hX)
  have hF : HasCardinalLT (Fin (Nat.card K.N) → Σ n, X _⦋n⦌) κ := by
    simp only [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_power,
      Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Cardinal.power_nat_le_max.trans_lt (max_lt hD (by simpa using hκ))
  refine hF.of_injective
    (fun (f : K ⟶ X) i ↦ ⟨(e.symm i).dim, f.app _ (e.symm i).simplex⟩) ?_
  intro a b hab
  ext n x
  obtain ⟨m, f, _, y, rfl⟩ := K.exists_nonDegenerate x
  let z : K.N := SSet.N.mk y.1 y.2
  have h := congrFun hab (e z)
  change (⟨(e.symm (e z)).dim, a.app _ (e.symm (e z)).simplex⟩ : Σ n : ℕ, X _⦋n⦌) =
    ⟨(e.symm (e z)).dim, b.app _ (e.symm (e z)).simplex⟩ at h
  rw [e.symm_apply_apply z] at h
  have hy := eq_of_heq (Sigma.mk.inj h).2
  change a.app _ (K.map f.op y.1) = b.app _ (K.map f.op y.1)
  rw [a.naturality_apply, b.naturality_apply]
  exact congrArg (X.map f.op) hy

private theorem minimalModelEquivalence {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    SSet.categoricalEquivalences (minimalModel p).ι := by
  have h := categoricalEquivalences_minimalModel_pullback p (𝟙 S)
  apply SSet.categoricalEquivalences.of_precomp
    (pullback.fst ((minimalModel p).ι ≫ p) (𝟙 S)) (minimalModel p).ι
    (SSet.categoricalEquivalences.of_isIso _)
  have w : pullback.fst ((minimalModel p).ι ≫ p) (𝟙 S) ≫ (minimalModel p).ι =
      pullback.map ((minimalModel p).ι ≫ p) (𝟙 S) p (𝟙 S) (minimalModel p).ι (𝟙 S)
        (𝟙 S) (by simp) (by simp) ≫ pullback.fst p (𝟙 S) := by simp
  rw [w]
  exact SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _)

private theorem smallMinimalOfEquivalence {Q F : SSet.{u}} [Q.Quasicategory]
    {κ : Cardinal.{v}} (hQ : IsKappaSmall Q κ) (hF : IsMinimalQuasicategory F)
    {f : Q ⟶ F} (hf : SSet.categoricalEquivalences f) : IsKappaSmall F κ := by
  let q := terminal.from Q
  let : InnerFibration q := (SSet.quasicategory_iff_innerFibration Q).1 ‹_›
  have hMin : IsMinimalQuasicategory (minimalModel q).toSSet := by
    have w : terminal.from (minimalModel q).toSSet = (minimalModel q).ι ≫ q :=
      terminal.hom_ext _ _
    change IsMinimalInnerFibration (terminal.from _)
    rw [w]
    exact isMinimalInnerFibration_minimalModel q
  let g := (minimalModel q).ι ≫ f
  have hg : SSet.categoricalEquivalences g :=
    SSet.categoricalEquivalences.comp_mem _ _ (minimalModelEquivalence q) hf
  let : IsIso g := hMin.isIso_of_categoricalEquivalences hF hg
  exact (hQ.of_mono (minimalModel q).ι).of_mono (inv g)

private theorem smallMinimalModelFiber {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (s : S _⦋0⦌) {κ : Cardinal.{v}}
    (h : ∃ (Q : SSet.{u}) (g : Q ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g) :
    IsKappaSmall (pullback ((minimalModel p).ι ≫ p)
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) κ := by
  let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let q := (minimalModel p).ι ≫ p
  let r := pullback.snd q b
  have hm : IsMinimalInnerFibration r :=
    (isMinimalInnerFibration_minimalModel p).of_isPullback (IsPullback.of_hasPullback q b)
  let : InnerFibration r := hm.1
  have hMin : IsMinimalQuasicategory (pullback q b) :=
    (isMinimalInnerFibration_iff_isMinimalQuasicategory r).1 hm
  let g := pullback.map q b p b (minimalModel p).ι (𝟙 _) (𝟙 _) (by simp [q]) (by simp)
  have hg : SSet.categoricalEquivalences g := categoricalEquivalences_minimalModel_pullback p b
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration r
  let : InnerFibration (pullback.snd p b) :=
    (innerFibration_iff _).2 (innerFibrations.pullback_snd p b
      (mem_innerFibrations p))
  let : (pullback p b).Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  obtain ⟨k, hk, hk'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  have he : SSet.categoricalEquivalences k :=
    (SSet.categoricalEquivalences_iff_exists_inverse k).2 ⟨g, hk', hk⟩
  obtain ⟨Q, f, h1, h2, h3⟩ := h
  let : Q.Quasicategory := h1
  exact smallMinimalOfEquivalence h2 hMin
    (SSet.categoricalEquivalences.comp_mem f k h3.categoricalEquivalences he)

open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (leftCylinderEndpoint lastOuterHornFinalEdge)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing

private theorem cartesianEdge_minimalModel_end {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} [InnerFibration p] (hp : IsCartesianFibration p) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCartesianEdge p e) :
    IsCartesianEdge p (e ≫ minimalModelRetraction p ≫ (minimalModel p).ι) := by
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let H := minimalModelHomotopy p
  let square := (e ▷ Δ[1]) ≫ H
  let lower := triangle10 ≫ square
  let upper := triangle01 ≫ square
  have hDiag : stdSimplex.δ 1 ≫ lower = stdSimplex.δ 1 ≫ upper := by
    simp only [lower, upper, ← Category.assoc, δ₁_triangle10, δ₁_triangle01]
  have hSquare := glue_unique lower upper hDiag square rfl rfl
  have hVert (i : Fin 2) : IsCartesianEdge p (leftCylinderEndpoint i Δ[1] ≫ square) := by
    have w : leftCylinderEndpoint i Δ[1] ≫ (e ▷ Δ[1]) =
        lift (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      all_goals simp [leftCylinderEndpoint, SSet.const_comp]
    change IsCartesianEdge p (leftCylinderEndpoint i Δ[1] ≫ (e ▷ Δ[1]) ≫ H)
    rw [← Category.assoc, w]
    let x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    let g := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H
    let a := Edge.mk' (SSet.yonedaEquiv g)
    have ha : IsIso (HomotopyCategory.homMk a) :=
      (isIso_homMk_iff_nonempty_invStruct _).2
        (isFiberEquivalence_cylinderEdge_minimalModelHomotopy p x).nonempty_invStruct
    have hca := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p a).1 ha).1
    simpa only [a, Edge.mk'_edge, Equiv.symm_apply_apply] using (isCartesianEdge_iff_shared _ _).2 ((isPCartesianEdge_iff_shared _ _).1 hca)
  have hLowerFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ lower) := by
    rw [← horizontal0_glue lower upper hDiag, ← hSquare]
    simpa [square, H, SSet.ι₀_comp_assoc] using he
  have hLowerLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ lower) := by
    rw [← vertical1_glue lower upper hDiag, ← hSquare]
    exact hVert 1
  have hUpperFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ upper) := by
    rw [← vertical0_glue lower upper hDiag, ← hSquare]
    exact hVert 0
  have hUpperLong : IsCartesianEdge p (stdSimplex.δ 1 ≫ upper) := by
    rw [← hDiag]
    exact (hp.isCartesianEdge_first_iff_long lower hLowerLast).1 hLowerFirst
  have hUpperBase : upper ≫ p = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ upper ≫ p := by
    have w : triangle01 ≫ fst (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.σ 0 := by
      simp [triangle01]
    change triangle01 ≫ (e ▷ Δ[1]) ≫ H ≫ p =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ triangle01 ≫ (e ▷ Δ[1]) ≫ H ≫ p
    rw [minimalModelHomotopy_comp, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      reassoc_of% w, ← Category.assoc (stdSimplex.δ 0) (stdSimplex.σ 0),
      stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  have hLast := hp.isCartesianEdge_last_of_vertical_first_of_long upper hUpperBase hUpperFirst hUpperLong
  rw [← horizontal1_glue lower upper hDiag, ← hSquare] at hLast
  simpa [square, H, SSet.ι₁_comp_assoc] using hLast

private theorem ambientCartesian_restrict_of_relativeRetraction {X S Y : SSet.{u}}
    {p : X ⟶ S} {i : Y ⟶ X} {r : X ⟶ Y}
    (hr : i ≫ r = 𝟙 Y) (hw : r ≫ i ≫ p = p)
    {e : (Δ[1] : SSet.{u}) ⟶ Y} (he : IsCartesianEdge p (e ≫ i)) :
    IsCartesianEdge (i ≫ p) e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d b sq h
  have square := (show CommSq (d ≫ i) _ p b from ⟨by simpa [Category.assoc] using sq.w⟩)
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 he
    n square (by rw [← Category.assoc, h])).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hr, Category.comp_id],
    by rw [Category.assoc, hw, l.fac_right]⟩

private theorem isCartesianFibration_minimalModel {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsCartesianFibration ((@minimalModel _ _ p hp.innerFibration).ι ≫ p) := by
  let : InnerFibration p := hp.innerFibration
  refine ⟨inferInstance, ?_⟩
  intro f y hy
  obtain ⟨e, hTarget, hBase, hE⟩ := hp.2 f (y ≫ (minimalModel p).ι)
    (by simpa only [Category.assoc] using hy)
  refine ⟨e ≫ minimalModelRetraction p, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hTarget, Category.assoc, ι_minimalModelRetraction, Category.comp_id]
  · rw [Category.assoc, minimalModelRetraction_comp, hBase]
  · apply ambientCartesian_restrict_of_relativeRetraction
      (ι_minimalModelRetraction p) (minimalModelRetraction_comp p)
    rw [Category.assoc]
    exact cartesianEdge_minimalModel_end hp hE


private abbrev InnerSquare {X S : SSet.{u}} (p : X ⟶ S) (A : X.Subcomplex) :=
  Σ d : InnerHornMap A.toSSet, {b : Δ[d.1 + 2] ⟶ S //
    CommSq d.2.2 (horn (d.1 + 2) d.2.1.1).ι (A.ι ≫ p) b}

private abbrev OuterSquare {X S : SSet.{u}} (p : X ⟶ S) (A : X.Subcomplex) :=
  Σ n : ℕ, Σ d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ A.toSSet,
    {b : Δ[0 + n + 2] ⟶ S //
      CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (A.ι ≫ p) b ∧
      IsCartesianEdge p (lastOuterHornFinalEdge n ≫ d ≫ A.ι)}

private abbrev CartesianLiftRequest {X S : SSet.{u}} (p : X ⟶ S) (A : X.Subcomplex) :=
  Σ b : (Δ[1] : SSet.{u}) ⟶ S, {y : (Δ[0] : SSet.{u}) ⟶ A.toSSet //
    y ≫ A.ι ≫ p = stdSimplex.δ 0 ≫ b}

private def innerFiller {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) {A : X.Subcomplex} (d : InnerSquare p A) :
    (CommSq.mk (show (d.1.2.2 ≫ A.ι) ≫ p =
      (horn (d.1.1 + 2) d.1.2.1.1).ι ≫ d.2.1 from
      by simpa only [Category.assoc] using d.2.2.w)).LiftStruct := by
  let : InnerFibration p := hp.innerFibration
  have s := (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
    d.1.2.1.2.1 d.1.2.1.2.2)).sq_hasLift
      (CommSq.mk (show (d.1.2.2 ≫ A.ι) ≫ p =
      (horn (d.1.1 + 2) d.1.2.1.1).ι ≫ d.2.1 from
      by simpa only [Category.assoc] using d.2.2.w))
  exact s.exists_lift.some

private def outerFiller {X S : SSet.{u}} {p : X ⟶ S}
    {A : X.Subcomplex} (d : OuterSquare p A) :
    (CommSq.mk (show (d.2.1 ≫ A.ι) ≫ p =
      (horn (0 + d.1 + 2) (Fin.last (0 + d.1 + 2))).ι ≫ d.2.2.1 from
      by simpa only [Category.assoc] using d.2.2.2.1.w)).LiftStruct := by
  have h := (isCartesianEdge_iff_hasLift_lastOuterHorn p (lastOuterHornFinalEdge d.1 ≫ d.2.1 ≫ A.ι)).1 d.2.2.2.2
  exact (h d.1 (CommSq.mk (by simpa only [Category.assoc] using d.2.2.2.1.w))
    (rfl)).exists_lift.some

private def cartesianLift {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) {A : X.Subcomplex} (d : CartesianLiftRequest p A) :
    {e : (Δ[1] : SSet.{u}) ⟶ X //
      stdSimplex.δ 0 ≫ e = d.2.1 ≫ A.ι ∧ e ≫ p = d.1 ∧ IsCartesianEdge p e} :=
  ⟨(hp.2 d.1 (d.2.1 ≫ A.ι) (by simpa only [Category.assoc] using d.2.2)).choose,
    (hp.2 d.1 (d.2.1 ≫ A.ι) (by simpa only [Category.assoc] using d.2.2)).choose_spec⟩

private def cartesianClosureStep {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (A : X.Subcomplex) : X.Subcomplex :=
  A ⊔ (⨆ d : InnerSquare p A, Subcomplex.range (innerFiller hp d).l) ⊔
    (⨆ d : OuterSquare p A, Subcomplex.range (outerFiller d).l) ⊔
    (⨆ d : CartesianLiftRequest p A, Subcomplex.range (cartesianLift hp d).1)

private theorem smallSup {X : SSet.{u}} {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {A B : X.Subcomplex} (hA : IsKappaSmall A.toSSet κ)
    (hB : IsKappaSmall B.toSSet κ) : IsKappaSmall (A ⊔ B).toSSet κ := by
  let stages : Bool → X.Subcomplex := fun b ↦ cond b A B
  have hstages : (⨆ b, stages b) = A ⊔ B := by simp [stages, iSup_bool_eq]
  rw [← hstages]
  exact IsKappaSmall.iSup _ (hasCardinalLT_of_finite Bool κ (Fact.out : κ.IsRegular).aleph0_le)
    (by intro b; cases b <;> assumption)

private theorem smallCartesianClosureStep {X S : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) {p : X ⟶ S}
    (hp : IsCartesianFibration p) (hS : IsKappaSmall S κ)
    {A : X.Subcomplex} (hA : IsKappaSmall A.toSSet κ) :
    IsKappaSmall (cartesianClosureStep hp A).toSSet κ := by
  have hI : HasCardinalLT (InnerSquare p A) κ :=
    hasCardinalLT_sigma _ κ (hasCardinalLT_innerHornMaps hκ hA) fun _ ↦
      (smallMapsFromFinite hκ hS).of_injective Subtype.val Subtype.val_injective
  have hO : HasCardinalLT (OuterSquare p A) κ :=
    hasCardinalLT_sigma _ κ (show HasCardinalLT ℕ κ from by simpa [HasCardinalLT] using hκ) fun _ ↦
      hasCardinalLT_sigma _ κ (smallMapsFromFinite hκ hA) fun _ ↦
        (smallMapsFromFinite hκ hS).of_injective Subtype.val Subtype.val_injective
  have hC : HasCardinalLT (CartesianLiftRequest p A) κ :=
    hasCardinalLT_sigma _ κ (smallMapsFromFinite hκ hS) fun _ ↦
      (smallMapsFromFinite hκ hA).of_injective Subtype.val Subtype.val_injective
  change IsKappaSmall (_ ⊔ _ ⊔ _ ⊔ _ : X.Subcomplex).toSSet κ
  apply smallSup (smallSup (smallSup hA (IsKappaSmall.iSup _ hI _)) (IsKappaSmall.iSup _ hO _))
    (IsKappaSmall.iSup _ hC _)
  all_goals exact fun _ ↦ hasCardinalLT_of_finite _ κ hκ.le


private def cartesianStage {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (A : X.Subcomplex) : ℕ → X.Subcomplex :=
  Nat.rec A (fun _ B ↦ cartesianClosureStep hp B)

private theorem cartesianStage_mono {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (A : X.Subcomplex) : Monotone (cartesianStage hp A) :=
  monotone_nat_of_le_succ fun n ↦ by
    change cartesianStage hp A n ≤ cartesianClosureStep hp (cartesianStage hp A n)
    exact le_sup_left.trans (le_sup_left.trans le_sup_left)

private theorem factorsThroughStage {X K : SSet.{u}} [K.Finite]
    (A : ℕ → X.Subcomplex) (hA : Monotone A)
    (f : K ⟶ (⨆ i, A i : X.Subcomplex).toSSet) :
    ∃ (i : ℕ) (g : K ⟶ (A i).toSSet),
      g ≫ SSet.Subcomplex.homOfLE (le_iSup A i) = f := by
  let F := hA.functor
  let c := Preorder.colimitCoconeOfIsLUB F (isLUB_iSup (f := A))
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u}
    (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit) f

/-- The small relative closure contains chosen Cartesian lifts and preserves
Cartesian edges under its inclusion. -/
private theorem exists_smallCartesianHull {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hS : IsKappaSmall S κ)
    (A : X.Subcomplex) (hA : IsKappaSmall A.toSSet κ) :
    ∃ B : X.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet κ ∧
      IsCartesianFibration (B.ι ≫ p) ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ B.toSSet,
        IsCartesianEdge (B.ι ≫ p) e → IsCartesianEdge p (e ≫ B.ι)) := by
  let T := cartesianStage hp A
  let B : X.Subcomplex := ⨆ i, T i
  let q := B.ι ≫ p
  have mono := cartesianStage_mono hp A
  have hT (n : ℕ) : IsKappaSmall (T n).toSSet κ := by
    induction n with
    | zero => exact hA
    | succ n hn => exact smallCartesianClosureStep hκ hp hS hn
  have hSmall : IsKappaSmall B.toSSet κ :=
    IsKappaSmall.iSup _ (show HasCardinalLT ℕ κ from by simpa [HasCardinalLT] using hκ) hT
  have relativeStep {K : SSet.{u}} [K.Finite] (f : K ⟶ B.toSSet) :
      ∃ (n : ℕ) (g : K ⟶ (T n).toSSet), g ≫ (T n).ι = f ≫ B.ι := by
    obtain ⟨n, g, hg⟩ := factorsThroughStage T mono f
    refine ⟨n, g, ?_⟩
    rw [← hg, Category.assoc, SSet.Subcomplex.homOfLE_ι]
  have inner : InnerFibration q := by
    apply (innerFibration_iff _).2
    rintro _ _ _ @⟨n, i, h0, hi⟩
    constructor
    intro d b sq
    obtain ⟨m, f, hf⟩ := relativeStep d
    let req : InnerSquare p (T m) := ⟨⟨n, ⟨i, h0, hi⟩, f⟩, b,
      ⟨by rw [← Category.assoc, hf, Category.assoc]; exact sq.w⟩⟩
    let l := innerFiller hp req
    have hl : Subcomplex.range l.l ≤ B :=
      (le_iSup (fun r : InnerSquare p (T m) ↦ Subcomplex.range (innerFiller hp r).l) req).trans
        (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_iSup T (m + 1)))))
    let g := Subcomplex.lift l.l hl
    exact CommSq.HasLift.mk' ⟨g, by
      apply (cancel_mono B.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
      exact hf, by
        change g ≫ B.ι ≫ p = b
        rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]⟩
  have restrictCart (e : (Δ[1] : SSet.{u}) ⟶ B.toSSet)
      (he : IsCartesianEdge p (e ≫ B.ι)) : IsCartesianEdge q e := by
    apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
    intro n d b sq eqEdge
    obtain ⟨m, f, hf⟩ := relativeStep d
    let req : OuterSquare p (T m) := ⟨n, f, b, ⟨
      ⟨by rw [← Category.assoc, hf, Category.assoc]; exact sq.w⟩,
      by rw [hf, ← Category.assoc, eqEdge]; exact he⟩⟩
    let l := outerFiller req
    have hl : Subcomplex.range l.l ≤ B :=
      (le_iSup (fun r : OuterSquare p (T m) ↦ Subcomplex.range (outerFiller r).l) req).trans
        (le_sup_right.trans (le_sup_left.trans (le_iSup T (m + 1))))
    let g := Subcomplex.lift l.l hl
    exact CommSq.HasLift.mk' ⟨g, by
      apply (cancel_mono B.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
      exact hf, by
        change g ≫ B.ι ≫ p = b
        rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]⟩
  have lifted (b : (Δ[1] : SSet.{u}) ⟶ S) (y : (Δ[0] : SSet.{u}) ⟶ B.toSSet)
      (h : y ≫ q = stdSimplex.δ 0 ≫ b) :
      ∃ e : (Δ[1] : SSet.{u}) ⟶ B.toSSet,
        stdSimplex.δ 0 ≫ e = y ∧ e ≫ q = b ∧
        IsCartesianEdge p (e ≫ B.ι) := by
    obtain ⟨m, f, hf⟩ := relativeStep y
    let req : CartesianLiftRequest p (T m) :=
      ⟨b, f, by rw [← Category.assoc, hf, Category.assoc]; exact h⟩
    let l := cartesianLift hp req
    have hl : Subcomplex.range l.1 ≤ B :=
      (le_iSup (fun r : CartesianLiftRequest p (T m) ↦ Subcomplex.range (cartesianLift hp r).1) req).trans
        (le_sup_right.trans (le_iSup T (m + 1)))
    let g := Subcomplex.lift l.1 hl
    refine ⟨g, ?_, ?_, ?_⟩
    · apply (cancel_mono B.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, l.2.1]
      exact hf
    · change g ≫ B.ι ≫ p = b
      rw [← Category.assoc, Subcomplex.lift_ι, l.2.2.1]
    · rw [Subcomplex.lift_ι]
      exact l.2.2.2
  have hq : IsCartesianFibration q := by
    refine ⟨inner, fun b y hy ↦ ?_⟩
    obtain ⟨e, hTarget, hBase, hE⟩ := lifted b y hy
    exact ⟨e, hTarget, hBase, restrictCart e hE⟩
  refine ⟨B, le_iSup T 0, hSmall, hq, fun e he ↦ ?_⟩
  apply hq.isCartesianEdge_comp_of_forall_exists hp (F := B.ι) (G := 𝟙 S)
    (by simp [q]) ?_ he
  intro y b h
  obtain ⟨a, hTarget, hBase, hCartesian⟩ := lifted b y h
  exact ⟨a, hTarget, hBase, restrictCart a hCartesian, hCartesian⟩


private theorem isIso_fiberInclusion_of_range_le {X S : SSet.{u}} (p : X ⟶ S)
    (B : X.Subcomplex) (s : S _⦋0⦌)
    (h : Subcomplex.range (pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) ≤ B) :
    IsIso (baseChangeMap (r := B.ι) (q := p) rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := by
  let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let f := baseChangeMap (r := B.ι) (q := p) rfl b
  let a := Subcomplex.lift (pullback.fst p b) h
  let g := pullback.lift a (pullback.snd p b) (by
    rw [← Category.assoc, Subcomplex.lift_ι, pullback.condition])
  refine ⟨⟨g, ?_, ?_⟩⟩
  · change f ≫ g = 𝟙 _
    apply pullback.hom_ext
    · apply (cancel_mono B.ι).1
      simp [f, g, a, baseChangeMap_fst]
    · simp [f, g, baseChangeMap_snd]
  · change g ≫ f = 𝟙 _
    apply pullback.hom_ext
    · simp [f, g, a, baseChangeMap_fst]
    · simp [f, g, baseChangeMap_snd]

private theorem smallBase_smallTotal {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hS : IsKappaSmall S κ)
    (hFiber : ∀ s : S _⦋0⦌, ∃ (Q : SSet.{u})
      (g : Q ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g) :
    ∃ (Q : SSet.{u}) (g : Q ⟶ X),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let : InnerFibration p := hp.innerFibration
  let M := minimalModel p
  let q := M.ι ≫ p
  have hq : IsCartesianFibration q := isCartesianFibration_minimalModel hp
  let F (s : S _⦋0⦌) := Subcomplex.range (pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
  let A : M.toSSet.Subcomplex := ⨆ s, F s
  have hA : IsKappaSmall A.toSSet κ := by
    apply IsKappaSmall.iSup _ (smallDegree hS 0)
    intro s
    apply LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi
      (Subcomplex.toRange (pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
    exact smallMinimalModelFiber p s (hFiber s)
  obtain ⟨B, hAB, hB, hf, hPreserves⟩ := exists_smallCartesianHull hq hκ hS A hA
  have hFB (s : S _⦋0⦌) : SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := by
    let : IsIso (baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
      isIso_fiberInclusion_of_range_le q B s ((le_iSup F s).trans hAB)
    exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_isIso _)
  let : InnerFibration (B.ι ≫ q) := hf.innerFibration
  exact ⟨_, B.ι ≫ M.ι, quasicategory_of_innerFibration (B.ι ≫ q), hB,
    (categoricalEquivalence_of_cartesianFibration_vertexFibers B.ι q hf hq hPreserves hFB).comp
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (minimalModelEquivalence p))⟩

/-- HTT Proposition 5.4.1.4. A Cartesian fibration of quasicategories
with an essentially `κ`-small base and essentially `κ`-small strict fibers
has an essentially `κ`-small total quasicategory. -/
theorem exists_smallCategoricalModel_of_cartesianFibration {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ)
    (hBase : ∃ (Q : SSet.{u}) (g : Q ⟶ S),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g)
    (hFiber : ∀ s : S _⦋0⦌, ∃ (Q : SSet.{u})
      (g : Q ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g) :
    ∃ (Q : SSet.{u}) (g : Q ⟶ X),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let : Fact κ.IsRegular := ⟨hκreg⟩
  obtain ⟨R, r, hR, hRsmall, hr⟩ := hBase
  let : R.Quasicategory := hR
  let q := pullback.snd p r
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p r) hp
  have hFib (t : R _⦋0⦌) : ∃ (Q : SSet.{u})
      (g : Q ⟶ pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ R)),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g := by
    let a : (Δ[0] : SSet.{u}) ⟶ R := SSet.const t
    have pb := ((IsPullback.of_hasPullback q a).flip.paste_vert
      (IsPullback.of_hasPullback p r).flip).flip
    have eq : a ≫ r = SSet.const (r.app (op ⦋0⦌) t) := SSet.const_comp t r
    rw [eq] at pb
    let e := pb.isoPullback
    obtain ⟨W, f, hW, hWsmall, hf⟩ := hFiber (r.app (op ⦋0⦌) t)
    exact ⟨W, f ≫ e.inv, hW, hWsmall, hf.comp
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (SSet.categoricalEquivalences.of_isIso _))⟩
  obtain ⟨Q, g, hQ, hQsmall, hg⟩ := smallBase_smallTotal hq hκ hRsmall hFib
  exact ⟨Q, g ≫ pullback.fst p r, hQ, hQsmall,
    hg.comp (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hp hr)⟩

end

end HigherToposTheory
