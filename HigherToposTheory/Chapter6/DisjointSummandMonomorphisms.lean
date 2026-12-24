module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.MonomorphismFactorization
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Coproducts of pairwise disjoint subobjects

Let `X` be an ∞-category with universal coproducts indexed by `I`, let `q` be a coproduct cone with
legs `ℓ i : x i ⟶ v`, and let `e : v ⟶ y` be a morphism. Suppose that the composites `x i ⟶ y` are
monomorphisms, and that an object with maps to `x i` and `x j` over `y` is initial when `i ≠ j`.
Then `e` is a monomorphism (`isMonomorphism_of_disjoint_summands`). So a coproduct of pairwise
disjoint subobjects of `y` is a subobject of `y`.

This is an input for HTT Lemma 6.2.4.4, where it is applied to coproducts of spaces.

## Proof

1. Let `φ : w ⟶ v` be a map such that `φ ≫ e` factors through `x i ⟶ y`. Pull the coproduct cone
   back along `φ`. The summands over `x k` for `k ≠ i` are initial, so the summand over `x i` is
   all of `w`, and `φ` factors through `ℓ i` (`eq_comp_summandEdge`).
2. Hence the base change of `e` along `x i ⟶ y` is an equivalence: it has a section, and by 1. the
   section is inverse to it (`isIso_baseChange_summand`).
3. Consider the base change `v ×_y v ⟶ v` of `e` along `e`. Over the summand `x i` it is the base
   change of 2., so it is an equivalence there. Since coproducts are universal, it is an
   equivalence. A morphism whose base change along itself is an equivalence is a monomorphism.
4. For empty `I` the object `v` is initial, and this is HTT Lemma 7.3.2.2.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
universe u
namespace HigherToposTheory
set_option backward.isDefEq.respectTransparency false
open DisjointCoproductPullback TruncatedCoproductMorphisms

section

variable {X : SSet.{u}} {I : Type u}

private theorem hasUniversalColimitsOfShape_of_iso {K K' : SSet.{u}} (e : K ≅ K')
    (h : HasUniversalColimitsOfShape K X) : HasUniversalColimitsOfShape K' X := by
  refine ⟨h.1, fun f g hg q hq ↦ ?_⟩
  refine (isColimitDiagram_iff_of_iso e (q ≫ g)).2 ?_
  rw [← Category.assoc]
  exact h.2 f g hg _ ((isColimitDiagram_iff_of_iso e q).1 hq)

/-- The summand of the source of a Cartesian transformation, over a given summand. -/
private theorem exists_summand_square [X.Quasicategory]
    {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X}
    {z : X _⦋0⦌} (r : X.Edge z (SSet.yonedaEquiv (apexPoint q)))
    {α : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X}
    (hEnd : α ≫ arrowEndpoint X 1 = q)
    (hApex : simplicialJoinInr _ _ ≫ α =
      SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm r.edge))) (k : I) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ summand α k)) =
        SSet.yonedaEquiv.symm r.edge ∧
      summand α k ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (summandEdge q k).edge := by
  constructor
  · rw [summand_target, hApex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  · rw [← summand_comp, hEnd]
    exact (edgeWithEndpoints_map _ _ _).symm

section Disjoint

variable [X.Quasicategory]
  (hExist : ∀ d : nerve (Discrete I) ⟶ X, ∃ c, IsInfinityColimit d c)
  (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) X)
  {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X} (hq : IsColimitDiagram q)
  {y : X _⦋0⦌} (e : X.Edge (SSet.yonedaEquiv (apexPoint q)) y)
  (hMono : ∀ (i : I) (g : X.Edge (SSet.yonedaEquiv (sourcePoint q i)) y),
    homMk g = homMk (summandEdge q i) ≫ homMk e → IsMonomorphism g)
  (hDisj : ∀ i j : I, i ≠ j → ∀ (w : X _⦋0⦌)
    (a : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (SSet.yonedaEquiv (sourcePoint q i)))
    (b : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (SSet.yonedaEquiv (sourcePoint q j))),
    a ≫ homMk (summandEdge q i) ≫ homMk e = b ≫ homMk (summandEdge q j) ≫ homMk e →
      IsInitial X w)

include hExist hUniv hq hMono hDisj in
/-- A map into the coproduct which lies over a summand factors through this summand. -/
private theorem eq_comp_summandEdge (i : I) {w : X _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (SSet.yonedaEquiv (apexPoint q)))
    (n : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (SSet.yonedaEquiv (sourcePoint q i)))
    (h : φ ≫ homMk e = n ≫ homMk (summandEdge q i) ≫ homMk e) :
    φ = n ≫ homMk (summandEdge q i) := by
  obtain ⟨f, rfl⟩ : ∃ f : X.Edge w (SSet.yonedaEquiv (apexPoint q)), homMk f = φ :=
    exists_edge_of_homotopyCategory_hom φ
  obtain ⟨α, hCart, hEnd, hApex⟩ := exists_cartesian_coproduct_cone q i hUniv.1
    (SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm f.edge))) (by
      apply SSet.yonedaEquiv.injective
      rw [constArrow_target, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, f.tgt_eq])
  have hr : IsColimitDiagram (α ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hExist).1 hUniv
      α hCart (hEnd.symm ▸ hq)
  have hk (k : I) := exists_square (summand α k) f (summandEdge q k)
    (exists_summand_square f hEnd hApex k).1 (exists_summand_square f hEnd hApex k).2
  choose wk l t _ ht hcomm _ using hk
  have ht' (k : I) : summand (α ≫ arrowEndpoint X 0) k = SSet.yonedaEquiv.symm (t k).edge := by
    rw [summand_comp, ht]
  have hinit (k : I) (hki : k ≠ i) : IsInitial X
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand (α ≫ arrowEndpoint X 0) k)) := by
    rw [ht', stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, (t k).src_eq]
    refine hDisj k i hki _ (homMk (l k)) (homMk (t k) ≫ n) ?_
    rw [← Category.assoc, ← hcomm, Category.assoc, h, Category.assoc]
  have hiso : IsIso (homMk (t i)) := by
    have := summand_isEquivalence_of_other_initial _ hr i hinit
    rw [ht'] at this
    exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) this
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk (summandEdge q i) ≫ homMk e)
  have hl : homMk (l i) = homMk (t i) ≫ n := (hMono i g hg).homMk_cancel (by
    rw [hg, ← Category.assoc, ← hcomm, Category.assoc, h, Category.assoc])
  rw [← cancel_epi (homMk (t i)), hcomm, hl, Category.assoc]

include hExist hUniv hq hMono hDisj in
/-- The base change of `e` along the composite of `e` with a summand is an equivalence. -/
private theorem isIso_baseChange_summand (i : I)
    {g : X.Edge (SSet.yonedaEquiv (sourcePoint q i)) y}
    (hg : homMk g = homMk (summandEdge q i) ≫ homMk e)
    (D : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (hD : IsCartesianEdge (arrowEndpoint X 1) D)
    (hr : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ D)) =
      SSet.yonedaEquiv.symm e.edge)
    (hb : D ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm g.edge) :
    IsEquivalenceEdge (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ D))) := by
  obtain ⟨w, l, t, hl, -, hcomm, h⟩ := exists_square D e g hr hb
  obtain ⟨hlift, hmono⟩ := h hD
  obtain ⟨s, hs₁, hs₂⟩ := hlift _ (homMk (summandEdge q i)) (𝟙 _) (by rw [Category.id_comp, hg])
  have ht : homMk t = homMk l ≫ homMk (summandEdge q i) :=
    eq_comp_summandEdge hExist hUniv hq e hMono hDisj i _ _ (by rw [hcomm, hg])
  have hls : homMk l ≫ s = 𝟙 _ := (hmono (hMono i g hg)).homMk_cancel (by
    rw [Category.assoc, hs₁, Category.id_comp, ht])
  have : IsIso (homMk l) := ⟨s, hls, hs₂⟩
  rw [← hl]
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm this

include hExist hUniv hq hMono hDisj in
private theorem isMonomorphism_of_disjoint_aux : IsMonomorphism e := by
  have hp := hUniv.1
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty I
  · have hK : Limits.IsInitial (nerve (Discrete I)) := Limits.IsInitial.ofUniqueHom
      (fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun x ↦ isEmptyElim (x.obj 0).as
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ isEmptyElim (x.obj 0).as })
      (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
        fun x ↦ isEmptyElim (x.obj 0).as)
    have hUniv' : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X :=
      hasUniversalColimitsOfShape_of_iso (hK.uniqueUpToIso initialIsInitial) hUniv
    exact isMonomorphism_of_isInitial_of_universalEmptyColimits hUniv' e
      ((isColimitDiagram_iff_isInitial_of_isInitial hK q).1 hq)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp _)
  let : InnerFibration (arrowEndpoint X 1) := hp.1
  obtain ⟨E, hEnd, hBase, hE⟩ := hp.2 (SSet.yonedaEquiv.symm e.edge)
    (SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm e.edge))) (constArrow_target _)
  have hEr : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) =
      SSet.yonedaEquiv.symm e.edge := by
    rw [hEnd, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  refine isMonomorphism_of_isCartesianEdge e hE hBase hEr ?_
  let t := stdSimplex.δ (1 : Fin 2) ≫ E
  have hbase' : t ≫ arrowEndpoint X 1 = simplicialJoinInr _ _ ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [Category.assoc, hBase, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
  -- the base change of the coproduct cone along the base change of `e`
  have hcase (i : I) {α : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X}
      (hα : IsCartesianTransformation α) (hαq : α ≫ arrowEndpoint X 1 = q)
      (hαt : simplicialJoinInr _ _ ≫ α = t) :
      IsEquivalenceEdge (arrowVertexEquiv X (SSet.yonedaEquiv
        (stdSimplex.δ (1 : Fin 2) ≫ summand α i))) := by
    let ℓ := summandEdge q i
    let g := ℓ.comp e
    let c := SSet.yonedaEquiv.symm (ℓ.compStruct e).simplex
    have hc₀ : stdSimplex.δ 0 ≫ c = SSet.yonedaEquiv.symm e.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm (ℓ.compStruct e).d₀
    have hc₁ : stdSimplex.δ 1 ≫ c = SSet.yonedaEquiv.symm g.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm (ℓ.compStruct e).d₁
    have hc₂ : stdSimplex.δ 2 ≫ c = summand q i := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg SSet.yonedaEquiv.symm (ℓ.compStruct e).d₂).trans (edgeWithEndpoints_map _ _ _)
    have hg : homMk g = homMk ℓ ≫ homMk e :=
      (HomotopyCategory.homMk_comp_homMk (ℓ.compStruct e)).symm
    obtain ⟨D, hDEnd, hDBase, hD⟩ := hp.2 (SSet.yonedaEquiv.symm g.edge)
      (SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm e.edge))) (by
        apply SSet.yonedaEquiv.injective
        rw [constArrow_target, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.tgt_eq, g.tgt_eq])
    have hDiso := isIso_baseChange_summand hExist hUniv hq e hMono hDisj i hg D hD (by
      rw [hDEnd, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]) hDBase
    obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := hE.exists_triangle D (hDEnd.trans hEnd.symm) c
      (hc₀.trans hBase.symm) (hc₁.trans hDBase.symm)
    have hαi : IsCartesianEdge (arrowEndpoint X 1) (summand α i) := by
      let j := summand (𝟙 (simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}))) i
      have hj : j ≫ α = summand α i := by rw [← summand_comp, Category.id_comp]
      rw [← hj]
      exact (isCartesianTransformation_iff_cartesianEdges α).1 hα j
    have h₀ : stdSimplex.δ (0 : Fin 2) ≫ summand α i =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by
      rw [summand_target, hαt]
      have hs : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
      rw [← Category.assoc, hs, Category.assoc, hσ₀]
    have h₁ : summand α i ≫ arrowEndpoint X 1 =
        (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 := by
      rw [← summand_comp, hαq, Category.assoc, hσ, hc₂]
    have hA := isCartesianEdge_first_of_isLocallyCartesianEdge_long σ (hσ₀.symm ▸ hE)
      (hσ₁.symm ▸ hD.isLocallyCartesianEdge) hαi h₀ h₁
    refine (isEquivalenceEdge_source_iff_of_isCartesianEdge hαi hA h₀ h₁).2 ?_
    have hs : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by decide
    rw [← Category.assoc, hs, Category.assoc, hσ₁]
    exact hDiso
  have hconv (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
      IsEquivalenceEdge (arrowVertexEquiv X v) ↔ IsIso (homMk (arrowVertexEdge v)) := by
    have h : (arrowVertexEdge v).edge = SSet.yonedaEquiv (arrowVertexEquiv X v) :=
      arrowVertexEdge_edge_eq v
    exact ⟨isIso_homMk_of_edge_eq _ _ h.symm, isIso_homMk_of_edge_eq _ _ h⟩
  obtain ⟨α, hα, hαq, hαt⟩ := exists_cartesian_coproduct_cone q i₀ hp t hbase'
  have h₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hExist).1 hUniv
      α hα (hαq.symm ▸ hq)
  have := isIso_apexVertex α h₀ (hαq.symm ▸ hq) fun i ↦ (hconv _).1 (hcase i hα hαq hαt)
  refine (hconv _).2 ?_
  rwa [apexVertex, show simplicialRightConePoint.app _ ≫ α = t from hαt] at this

end Disjoint

end

public section

variable {X : SSet.{u}} {I : Type u}

/-- **A coproduct of pairwise disjoint subobjects is a subobject.** Let `q` be a coproduct cone with
legs `ℓ i : x i ⟶ v` in an ∞-category whose colimits of the shape `I` exist and are universal, and
let `e : v ⟶ y` be a morphism. Suppose that every composite `x i ⟶ y` is a monomorphism, and that
an object with maps to `x i` and `x j` over `y`, for `i ≠ j`, is initial. Then `e` is a
monomorphism. -/
theorem isMonomorphism_of_disjoint_summands [X.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) X)
    {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X} (hq : IsColimitDiagram q)
    {x : I → X _⦋0⦌} {v y : X _⦋0⦌} (ℓ : ∀ i, X.Edge (x i) v)
    (hℓ : ∀ i, SSet.yonedaEquiv.symm (ℓ i).edge = summand q i)
    (hv : SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ q) = v) (e : X.Edge v y)
    (hMono : ∀ (i : I) (g : X.Edge (x i) y),
      homMk g = homMk (ℓ i) ≫ homMk e → IsMonomorphism g)
    (hDisj : ∀ i j : I, i ≠ j → ∀ (w : X _⦋0⦌)
      (a : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (x i))
      (b : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (x j)),
      a ≫ homMk (ℓ i) ≫ homMk e = b ≫ homMk (ℓ j) ≫ homMk e → IsInitial X w) :
    IsMonomorphism e := by
  subst hv
  obtain rfl : x = fun i ↦ SSet.yonedaEquiv (sourcePoint q i) := funext fun i ↦ by
    rw [show sourcePoint q i = _ from (summand_source q i).symm, ← hℓ,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, (ℓ i).src_eq]
  obtain rfl : ℓ = fun i ↦ summandEdge q i := funext fun i ↦
    Edge.ext (SSet.yonedaEquiv.symm.injective
      ((hℓ i).trans (edgeWithEndpoints_map _ _ _).symm))
  exact isMonomorphism_of_disjoint_aux hExist hUniv hq e hMono hDisj

end

end HigherToposTheory
