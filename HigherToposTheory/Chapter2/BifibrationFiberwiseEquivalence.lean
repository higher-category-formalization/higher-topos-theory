module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.RealizedKanComparison
public import HigherToposTheory.Chapter2.BifibrationStrictFibers

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Fiberwise equivalences of bifibrations

[HTT Proposition 2.4.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=158),
April 2017, printed pp. 140–141.

Let `p : X ⟶ Y` and `q : Y ⟶ S ⊗ T` be maps of simplicial sets such that `q` and `p ≫ q` are
bifibrations. If `p` induces a homotopy equivalence `X_(s,t) ⟶ Y_(s,t)` on strict fibers over
each vertex `(s, t)` of `S ⊗ T`, then `p` is a categorical equivalence.

The proof follows the source:
* Testing on products of standard simplices (`categoricalEquivalence_of_productSimplexTests`)
  reduces to the case where `S` and `T` are standard simplices, hence ∞-categories.
* Over a fixed vertex `t` of `T`, the fibers `X_t` and `Y_t` are left fibered over `S`
  (`IsBifibration.isLeftFibration_fiberProj`), and their iterated fibers over `s` agree with the
  simultaneous fibers over `(s, t)` (`bifibrationIteratedFiberIso_naturality`). The dual of
  HTT Corollary 2.4.4.4 (`categoricalEquivalence_of_leftFibration_vertexFibers`, obtained from
  `categoricalEquivalence_of_cartesianFibration_vertexFibers` via simplicial opposition) shows
  that each `p_t : X_t ⟶ Y_t` is a categorical equivalence.
* By HTT Lemma 2.4.7.5 (`IsBifibration.isCartesianFibration_snd`,
  `IsBifibration.isCartesianEdge_snd_iff`), the projections to `T` are Cartesian fibrations and
  `p` automatically preserves Cartesian edges. Applying
  `categoricalEquivalence_of_cartesianFibration_vertexFibers` (HTT Corollary 2.4.4.4) concludes.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- Every strict fiber of a bifibration over a vertex `(s, t)` of `S ⊗ T` is a Kan complex. -/
theorem IsBifibration.kanComplex_vertexFiber {X S T : SSet.{u}} {p : X ⟶ S ⊗ T}
    (hp : IsBifibration p) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    (pullback p (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hL : leftFibrations (bifibrationFiberProj p t) :=
    (isLeftFibration_iff_leftFibrations _).1 (hp.isLeftFibration_fiberProj t)
  let : (pullback (bifibrationFiberProj p t) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ hL _
  exact kanComplex_of_iso (isPullback_bifibrationIteratedFiber p s t).isoPullback

private theorem opIso_inv_comp_opFunctor_const {S : SSet.{u}} (s : S.op _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (SSet.const (SSet.opObjEquiv s) : (Δ[0] : SSet.{u}) ⟶ S) =
      SSet.const s := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply SSet.opObjEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply]
  have h0 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _
  rw [h0]
  exact SSet.yonedaEquiv_const (SSet.opObjEquiv s)

/-- A map between left fibrations over an arbitrary simplicial base that induces categorical
equivalences on all strict vertex fibers is a categorical equivalence. This is the dual of
HTT Corollary 2.4.4.4 for left fibrations, obtained by simplicial opposition from
`categoricalEquivalence_of_cartesianFibration_vertexFibers`. -/
theorem categoricalEquivalence_of_leftFibration_vertexFibers {X Y S : SSet.{u}}
    (r : X ⟶ Y) (u : Y ⟶ S) {p : X ⟶ S} (w : r ≫ u = p)
    (hp : IsLeftFibration p) (hu : IsLeftFibration u)
    (hFiber : ∀ s : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) :
    SimplicialMap.IsCategoricalEquivalence r := by
  subst p
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hrOp : IsRightFibration (SSet.opFunctor.map r ≫ SSet.opFunctor.map u) := by
    rw [← Functor.map_comp]
    exact (isLeftFibration_iff_op_isRightFibration _).1 hp
  have huOp : IsRightFibration (SSet.opFunctor.map u) :=
    (isLeftFibration_iff_op_isRightFibration _).1 hu
  obtain ⟨hCartR, _⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hrOp
  obtain ⟨hCartU, hAllU⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 huOp
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (SSet.categoricalEquivalences_op_iff r).1
  suffices SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map r) from
    this.categoricalEquivalences
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers
    (SSet.opFunctor.map r) (SSet.opFunctor.map u) hCartR hCartU
    (fun e _ ↦ hAllU (e ≫ SSet.opFunctor.map r))
  intro s
  let s₀ : S _⦋0⦌ := SSet.opObjEquiv s
  let v₀ : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s₀
  let ι₀ : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso ⦋0⦌).inv
  have hι : ι₀ ≫ SSet.opFunctor.map v₀ = SSet.const s := opIso_inv_comp_opFunctor_const s
  have hPbX0 := (IsPullback.of_hasPullback (r ≫ u) v₀).map SSet.opFunctor
  have hPbY0 := (IsPullback.of_hasPullback u v₀).map SSet.opFunctor
  have hPbX : IsPullback
      (SSet.opFunctor.map (pullback.fst (r ≫ u) v₀))
      (SSet.opFunctor.map (pullback.snd (r ≫ u) v₀) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map r ≫ SSet.opFunctor.map u) (SSet.const s) := by
    rw [← Functor.map_comp, ← hι]
    refine IsPullback.of_iso hPbX0 (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [ι₀])
  have hPbY : IsPullback
      (SSet.opFunctor.map (pullback.fst u v₀))
      (SSet.opFunctor.map (pullback.snd u v₀) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map u) (SSet.const s) := by
    rw [← hι]
    refine IsPullback.of_iso hPbY0 (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [ι₀])
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  refine (categoricalEquivalences.arrow_mk_iso_iff (Arrow.isoMk hPbX.isoPullback hPbY.isoPullback ?_)).1
    ((SSet.categoricalEquivalences_op_iff _).2 (hFiber s₀).categoricalEquivalences)
  change hPbX.isoPullback.hom ≫
      baseChangeMap (r := SSet.opFunctor.map r) (q := SSet.opFunctor.map u)
        (p := SSet.opFunctor.map r ≫ SSet.opFunctor.map u) rfl (SSet.const s) =
    SSet.opFunctor.map (baseChangeMap rfl v₀) ≫ hPbY.isoPullback.hom
  apply pullback.hom_ext
  · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, baseChangeMap_fst,
      IsPullback.isoPullback_hom_fst_assoc, ← Functor.map_comp]
  · simp only [Category.assoc, IsPullback.isoPullback_hom_snd, baseChangeMap_snd,
      ← Functor.map_comp_assoc]

/-- The quasicategory-first-factor case of HTT Proposition 2.4.7.6. When `S` is an ∞-category,
each fiber `X_t ⟶ Y_t` is a map of left fibrations over `S` that is a categorical equivalence on
every vertex fiber, hence a categorical equivalence by
`categoricalEquivalence_of_leftFibration_vertexFibers`. By Lemma 2.4.7.5, the projections to `T`
are Cartesian fibrations and `p` preserves Cartesian edges, so
`categoricalEquivalence_of_cartesianFibration_vertexFibers` concludes. -/
theorem categoricalEquivalence_of_bifibration_vertexFibers_of_quasicategory
    {X Y S T : SSet.{u}} [S.Quasicategory] (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌), SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
        (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  have hpCart : IsCartesianFibration (p ≫ (q ≫ snd S T)) := by
    rw [← Category.assoc]
    exact hpq.isCartesianFibration_snd
  have hqCart : IsCartesianFibration (q ≫ snd S T) := hq.isCartesianFibration_snd
  have hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      IsCartesianEdge (p ≫ (q ≫ snd S T)) e → IsCartesianEdge (q ≫ snd S T) (e ≫ p) := by
    intro e he
    rw [← Category.assoc, hpq.isCartesianEdge_snd_iff] at he
    rw [hq.isCartesianEdge_snd_iff]
    have hEq : e ≫ (p ≫ q) ≫ fst S T = (e ≫ p) ≫ q ≫ fst S T := by simp only [Category.assoc]
    rwa [hEq] at he
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers p (q ≫ snd S T)
    hpCart hqCart hPreserves
  intro t
  have hFiberT : SimplicialMap.IsCategoricalEquivalence (bifibrationFiberMap p q t) := by
    apply categoricalEquivalence_of_leftFibration_vertexFibers (bifibrationFiberMap p q t)
      (bifibrationFiberProj q t) (bifibrationFiberMap_proj p q t)
      (hpq.isLeftFibration_fiberProj t) (hq.isLeftFibration_fiberProj t)
    intro s
    have hNat := bifibrationIteratedFiberIso_naturality p q s t
    apply (SimplicialMap.IsCategoricalEquivalence.of_isIso
      (isPullback_bifibrationIteratedFiber q s t).isoPullback.hom).of_postcomp
    rw [hNat]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp (hFiber s t)
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hFiberT ⊢
  let eX : pullback (p ≫ (q ≫ snd S T)) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) ≅
      bifibrationFiber (p ≫ q) t :=
    pullback.congrHom (Category.assoc p q (snd S T)).symm rfl
  refine (categoricalEquivalences.arrow_mk_iso_iff (Arrow.isoMk eX (Iso.refl _) ?_)).2 hFiberT
  change eX.hom ≫ bifibrationFiberMap p q t =
    baseChangeMap (r := p) (q := q ≫ snd S T) (p := p ≫ (q ≫ snd S T)) rfl (SSet.const t) ≫ 𝟙 _
  rw [Category.comp_id]
  apply pullback.hom_ext
  · simp [eX, baseChangeMap_fst]
  · simp [eX, baseChangeMap_snd]

/-- HTT Proposition 2.4.7.6, stated with categorical equivalences on the strict vertex fibers.
Testing after base change along products of standard simplices
(`categoricalEquivalence_of_productSimplexTests`) reduces to the case where `S` and `T` are
standard simplices, hence ∞-categories. -/
theorem categoricalEquivalence_of_bifibration_vertexFibers_of_categoricalEquivalence
    {X Y S T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌), SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
        (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply categoricalEquivalence_of_productSimplexTests p q
  intro m n a b
  let p' := baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl (a ⊗ₘ b)
  let q' := pullback.snd q (a ⊗ₘ b)
  have hw : p' ≫ q' = pullback.snd (p ≫ q) (a ⊗ₘ b) := baseChangeMap_snd rfl (a ⊗ₘ b)
  have hq' : IsBifibration q' := hq.of_isPullback (IsPullback.of_hasPullback q (a ⊗ₘ b))
  have hpq' : IsBifibration (p' ≫ q') := by
    rw [hw]
    exact hpq.of_isPullback (IsPullback.of_hasPullback (p ≫ q) (a ⊗ₘ b))
  apply categoricalEquivalence_of_bifibration_vertexFibers_of_quasicategory p' q' hpq' hq'
  intro s' t'
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) :=
    lift (SSet.const s') (SSet.const t')
  have hv : v ≫ (a ⊗ₘ b) =
      lift (SSet.const (a.app (op ⦋0⦌) s') : (Δ[0] : SSet.{u}) ⟶ S)
        (SSet.const (b.app (op ⦋0⦌) t')) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
        SSet.const_comp]
  exact (categoricalEquivalence_iteratedBaseChange_iff p q (a ⊗ₘ b) v hw).2
    (by rw [hv]; exact hFiber _ _)

/-- **HTT Proposition 2.4.7.6.** Let `p : X ⟶ Y` and `q : Y ⟶ S ⊗ T` be maps of simplicial
sets such that `q` and `p ≫ q` are bifibrations. If `p` induces a simplicial homotopy
equivalence `X_(s,t) ⟶ Y_(s,t)` on strict fibers over each vertex `(s, t)` of `S ⊗ T`, then `p`
is a categorical equivalence. -/
theorem categoricalEquivalence_of_bifibration_vertexFibers
    {X Y S T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌),
      HasSimplicialHomotopyInverse
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
          (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply categoricalEquivalence_of_bifibration_vertexFibers_of_categoricalEquivalence p q hpq hq
  intro s t
  let : (pullback (p ≫ q) (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))).KanComplex :=
    hpq.kanComplex_vertexFiber s t
  let : (pullback q (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))).KanComplex :=
    hq.kanComplex_vertexFiber s t
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 (hFiber s t))

/-- HTT Proposition 2.4.7.6, stated with geometric weak homotopy equivalences on the strict vertex
fibers. Because each fiber of a bifibration over a vertex `(s, t)` is a Kan complex, geometric
weak homotopy equivalence agrees with simplicial homotopy equivalence on every fiber. -/
theorem categoricalEquivalence_of_bifibration_vertexFibers_of_weakHomotopyEquivalence
    {X Y S T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌),
      simplicialGeometricWeakEquivalences
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
          (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply categoricalEquivalence_of_bifibration_vertexFibers p q hpq hq
  intro s t
  let : (pullback (p ≫ q) (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))).KanComplex :=
    hpq.kanComplex_vertexFiber s t
  let : (pullback q (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))).KanComplex :=
    hq.kanComplex_vertexFiber s t
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hFiber s t))

/-- HTT Proposition 2.4.7.6, indexed directly by vertices `v : (S ⊗ T) _⦋0⦌` of the product. -/
theorem categoricalEquivalence_of_bifibration_vertexFibers_of_vertex
    {X Y S T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ v : (S ⊗ T) _⦋0⦌,
      HasSimplicialHomotopyInverse
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S ⊗ T))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply categoricalEquivalence_of_bifibration_vertexFibers p q hpq hq
  intro s t
  let v : (S ⊗ T) _⦋0⦌ :=
    SSet.yonedaEquiv (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t))
  have hv : lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t) = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [hv]
  exact hFiber v

/-- A fiberwise homotopy equivalence of bifibrations remains a categorical equivalence after any
product base change `a ⊗ₘ b : S' ⊗ T' ⟶ S ⊗ T`. -/
theorem categoricalEquivalence_baseChangeMap_of_bifibration_vertexFibers
    {X Y S T S' T' : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ S ⊗ T) (a : S' ⟶ S) (b : T' ⟶ T)
    (hpq : IsBifibration (p ≫ q)) (hq : IsBifibration q)
    (hFiber : ∀ (s : S _⦋0⦌) (t : T _⦋0⦌),
      HasSimplicialHomotopyInverse
        (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
          (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)))) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl (a ⊗ₘ b)) := by
  let p' := baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl (a ⊗ₘ b)
  let q' := pullback.snd q (a ⊗ₘ b)
  have hw : p' ≫ q' = pullback.snd (p ≫ q) (a ⊗ₘ b) := baseChangeMap_snd rfl (a ⊗ₘ b)
  have hq' : IsBifibration q' := hq.of_isPullback (IsPullback.of_hasPullback q (a ⊗ₘ b))
  have hpq' : IsBifibration (p' ≫ q') := by
    rw [hw]
    exact hpq.of_isPullback (IsPullback.of_hasPullback (p ≫ q) (a ⊗ₘ b))
  apply categoricalEquivalence_of_bifibration_vertexFibers_of_categoricalEquivalence p' q' hpq' hq'
  intro s' t'
  let v : (Δ[0] : SSet.{u}) ⟶ S' ⊗ T' := lift (SSet.const s') (SSet.const t')
  have hv : v ≫ (a ⊗ₘ b) =
      lift (SSet.const (a.app (op ⦋0⦌) s') : (Δ[0] : SSet.{u}) ⟶ S)
        (SSet.const (b.app (op ⦋0⦌) t')) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
        SSet.const_comp]
  apply (categoricalEquivalence_iteratedBaseChange_iff p q (a ⊗ₘ b) v hw).2
  rw [hv]
  let : (pullback (p ≫ q) (lift (SSet.const (a.app (op ⦋0⦌) s') : (Δ[0] : SSet.{u}) ⟶ S)
      (SSet.const (b.app (op ⦋0⦌) t')))).KanComplex :=
    hpq.kanComplex_vertexFiber _ _
  let : (pullback q (lift (SSet.const (a.app (op ⦋0⦌) s') : (Δ[0] : SSet.{u}) ⟶ S)
      (SSet.const (b.app (op ⦋0⦌) t')))).KanComplex :=
    hq.kanComplex_vertexFiber _ _
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 (hFiber _ _))

end HigherToposTheory
