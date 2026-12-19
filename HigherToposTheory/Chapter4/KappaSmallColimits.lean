module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.KappaClosed
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.FiniteColimits
import LeanFormalizations.Quasicategories.CardinalSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# κ-small colimits from pushouts and coproducts

[HTT Propositions 4.4.2.6 and 4.4.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=314)
(April 9, 2017, printed pp. 296–297) build colimits of `κ`-small diagrams from pushouts and
`κ`-small coproducts, and test their preservation on these two kinds of colimit.

The printed proof first treats a shape `K` of finite dimension, by induction on the dimension.
This module proves that case for every cardinal `κ`. Mathlib's relative cell structure of
`∅ ⊆ K` presents the `(d + 1)`-skeleton as the pushout of the `d`-skeleton along a coproduct of
boundary inclusions `∂Δ[d] ⊆ Δ[d]`, one for each nondegenerate `d`-simplex
(`SSet.relativeCellComplexOfMono.isPushout`). Proposition 4.4.2.2
(`exists_isColimitDiagram_of_isPushout`, `isColimitDiagram_postcomp_of_isPushout`) reduces the
step to the skeleton and the two coproducts. Proposition 4.4.1.1 reduces a colimit over a
coproduct of shapes to a coproduct of colimits. The shapes `∂Δ[d]` and `Δ[d]` are finite, and the
empty coproduct is an initial object, so Corollaries 4.4.2.4 and 4.4.2.5 supply their colimits
and their preservation.

* `exists_isColimitDiagram_of_admitsKappaSmallCoproducts_of_hasDimensionLT`: if `C` admits
  pushouts and `κ`-small coproducts, every diagram indexed by a `κ`-small simplicial set of
  finite dimension has a colimit.
* `isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT`: under the
  same hypotheses on `C`, a functor preserving pushouts and `κ`-small coproducts preserves
  these colimits.
* `isKappaClosed_aleph0_of_admitsKappaSmallCoproducts`: for `κ = ω` every `κ`-small shape is
  finite, so Corollary 4.4.2.4 gives Proposition 4.4.2.6 in this case.
* `exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts` and
  `isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts`: the existence and the
  preservation of colimits over a coproduct of fewer than `κ` shapes, from Proposition 4.4.1.1.

The unqualified names are left for the full propositions. For an infinite-dimensional shape the
printed proof compares the colimit with a sequential colimit along the skeleta by
Corollary 4.2.3.10, which is not yet available.

`κ`-small means having fewer than `κ` nondegenerate simplices (`HasCardinalLT K.N κ`), the
unfolding of the shared `LeanFormalizations.Quasicategories.IsKappaSmall` used by
`IsKappaClosed`. A `κ`-small coproduct is indexed by a type in the universe of the simplicial
sets with fewer than `κ` elements.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open SSet

noncomputable section

/-- A simplicial set `C` admits `κ`-small coproducts if every family of fewer than `κ` objects has
a coproduct (HTT §4.4.1). -/
def AdmitsKappaSmallCoproducts (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ (A : Type u), HasCardinalLT A κ → ∀ X : A → C _⦋0⦌,
    ∃ c : (simplicialUndercategory (discreteDiagram X)) _⦋0⦌, IsCoproduct X c

/-- A map `f : C ⟶ D` preserves `κ`-small coproducts if it carries every coproduct diagram
indexed by a set with fewer than `κ` elements to a coproduct diagram. -/
def PreservesKappaSmallCoproducts {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ (A : Type u), HasCardinalLT A κ →
    ∀ g : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C,
      IsCoproductDiagram g → IsCoproductDiagram (g ≫ f)

/-! ### The empty coproduct -/

/-- The nerve of the empty discrete category is an initial simplicial set. -/
def isInitialNerveDiscretePEmpty : Limits.IsInitial (nerve (Discrete PEmpty.{u + 1})) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x.obj 0).as.elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.obj 0).as.elim })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.obj 0).as.elim)

/-- The empty type is `κ`-small when `κ > 0`. -/
private theorem hasCardinalLT_pEmpty {κ : Cardinal.{v}} (hκ : 0 < κ) :
    HasCardinalLT PEmpty.{u + 1} κ := by
  simpa [HasCardinalLT] using hκ

/-- A `κ`-small type witnesses `κ > 0`. -/
private theorem pos_of_hasCardinalLT {X : Type u} {κ : Cardinal.{v}} (h : HasCardinalLT X κ) :
    0 < κ := by
  simpa using lt_of_le_of_lt zero_le h

/-- `κ`-small coproducts with `κ > 0` give an initial object, the coproduct of the empty
family. -/
theorem hasInitialObject_of_admitsKappaSmallCoproducts {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : AdmitsKappaSmallCoproducts C κ) (hκ : 0 < κ) : HasInitialObject C := by
  obtain ⟨c, hc⟩ := hC PEmpty (hasCardinalLT_pEmpty hκ) PEmpty.elim
  exact (exists_isInfinityColimit_iff_exists_isInitial_of_isInitial
    isInitialNerveDiscretePEmpty _).1 ⟨c, hc⟩

/-- A map preserving `κ`-small coproducts with `κ > 0` preserves the empty coproduct, so it
preserves initial objects. -/
theorem preservesInitialObjects_of_preservesKappaSmallCoproducts {C D : SSet.{u}}
    {κ : Cardinal.{v}} {f : C ⟶ D} (hf : PreservesKappaSmallCoproducts f κ) (hκ : 0 < κ) :
    PreservesInitialObjects f := by
  have h0 := hasCardinalLT_pEmpty.{u} hκ
  intro x hx
  let hE := isInitialNerveDiscretePEmpty.{u}
  let g : simplicialJoin (nerve (Discrete PEmpty.{u + 1})) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinLeftUnitIso hE Δ[0]).inv ≫ SSet.yonedaEquiv.symm x
  have hg : simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ g = SSet.yonedaEquiv.symm x := by
    rw [← simplicialJoinLeftUnitIso_hom hE, Iso.hom_inv_id_assoc]
  have hgc : IsCoproductDiagram g := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial hE g).2 ?_
    rw [hg, Equiv.apply_symm_apply]
    exact hx
  have h := (isColimitDiagram_iff_isInitial_of_isInitial hE (g ≫ f)).1 (hf PEmpty h0 g hgc)
  rwa [← Category.assoc, hg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h

/-- With pushouts and the empty coproduct, `C` has all finite colimits (Corollary 4.4.2.4). -/
theorem admitsFiniteColimits_of_admitsKappaSmallCoproducts {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hPush : AdmitsPushouts C) (hC : AdmitsKappaSmallCoproducts C κ)
    (hκ : 0 < κ) : AdmitsFiniteColimits C :=
  (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).2
    ⟨hasInitialObject_of_admitsKappaSmallCoproducts hC hκ, hPush⟩

/-! ### Colimits over coproducts of shapes (Proposition 4.4.1.1) -/

/-- Existence half of Proposition 4.4.1.1 for `κ`-small coproducts. If each summand of `∐ K`
admits colimits and `C` admits `κ`-small coproducts, then every diagram on a coproduct of fewer
than `κ` shapes has a colimit. -/
theorem exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts {C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} (hC : AdmitsKappaSmallCoproducts C κ) {A : Type u}
    (hA : HasCardinalLT A κ) {K : A → SSet.{u}}
    (hK : ∀ α (q : K α ⟶ C), ∃ qBar : simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl (K α) Δ[0] ≫ qBar = q ∧ IsColimitDiagram qBar)
    (p : ∐ K ⟶ C) :
    ∃ pBar : simplicialJoin (∐ K) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl (∐ K) Δ[0] ≫ pBar = p ∧ IsColimitDiagram pBar := by
  choose qBar hq hc using fun α ↦ hK α (Sigma.ι K α ≫ p)
  have hp : Sigma.desc (fun α ↦ Sigma.ι K α ≫ p) = p := Sigma.hom_ext _ _ fun α ↦ by simp
  obtain ⟨c, hcop⟩ := hC A hA fun α ↦ rightConePoint (qBar α)
  obtain ⟨e, he⟩ := (exists_isInfinityColimit_sigma_iff _ qBar hq hc).2 ⟨c, hcop⟩
  exact ⟨(simplicialUndercategoryVertexEquiv _ e).val,
    (simplicialUndercategoryVertexEquiv _ e).property.trans hp,
    (isInfinityColimit_iff_isColimitDiagram _ e).1 he⟩

/-- Preservation half of Proposition 4.4.1.1 for `κ`-small coproducts. If `f` preserves
`κ`-small coproducts and the colimits of each summand, then `f` preserves colimit diagrams on a
coproduct of fewer than `κ` shapes. -/
theorem isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : PreservesKappaSmallCoproducts f κ)
    {A : Type u} (hA : HasCardinalLT A κ) {K : A → SSet.{u}}
    (hK : ∀ α (q : K α ⟶ C), ∃ qBar : simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl (K α) Δ[0] ≫ qBar = q ∧ IsColimitDiagram qBar ∧
        IsColimitDiagram (qBar ≫ f))
    (pBar : simplicialJoin (∐ K) (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) := by
  let P : ∀ α, K α ⟶ C := fun α ↦ Sigma.ι K α ≫ simplicialJoinInl (∐ K) Δ[0] ≫ pBar
  choose qBar hq hc hcf using fun α ↦ hK α (P α)
  have hp : simplicialJoinInl (∐ K) Δ[0] ≫ pBar = Sigma.desc P :=
    Sigma.hom_ext _ _ fun α ↦ by simp [P]
  let inl := Limits.Sigma.map fun α ↦ simplicialJoinInl (K α) (Δ[0] : SSet.{u})
  let pts := (discreteNerveIsoCoproduct A).hom ≫
    Limits.Sigma.map fun α ↦ simplicialJoinInr (K α) (Δ[0] : SSet.{u})
  -- Lift the cocone `pBar` along the trivial Kan fibration `C_{(∐ qBar)/} ⟶ C_{(∐ P)/}`.
  let cP := (simplicialUndercategoryVertexEquiv (Sigma.desc P)).symm ⟨pBar, hp⟩
  have hcP : IsInfinityColimit (Sigma.desc P) cP := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hpBar
  obtain ⟨cBar, hcBar⟩ := trivialKanFibrations_surjective_zero
    (trivialKanFibrations_coproductColimitLeftMap P qBar hq hc) cP
  let v := (simplicialUndercategoryVertexEquiv _ cBar).val
  have hv : simplicialJoinInl _ Δ[0] ≫ v = Sigma.desc qBar :=
    (simplicialUndercategoryVertexEquiv _ cBar).property
  have hφ : joinMapLeft (Y := (Δ[0] : SSet.{u})) inl ≫ v = pBar := by
    have h : (simplicialUndercategoryVertexEquiv _
        ((coproductColimitLeftMap P qBar hq).app (op ⦋0⦌) cBar)).val =
        joinMapLeft (Y := (Δ[0] : SSet.{u})) inl ≫ v := by
      rw [coproductColimitLeftMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id]
    rw [hcBar, Equiv.apply_symm_apply] at h
    exact h.symm
  -- Its restriction to the cone points is a coproduct, which `f` preserves.
  have hψ : IsCoproductDiagram (joinMapLeft (Y := (Δ[0] : SSet.{u})) pts ≫ v) := by
    have h := (isInfinityColimit_coproductColimitSpan_iff P qBar hq hc cBar).1 (hcBar ▸ hcP)
    rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, coproductColimitRightMap,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h
    exact h
  have hψf := hf A hA _ hψ
  -- Compare in `D` through the cocone `v ≫ f` over `∐ (qBar ≫ f)`.
  let qBar' : ∀ α, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ D := fun α ↦ qBar α ≫ f
  have hq' : ∀ α, simplicialJoinInl (K α) Δ[0] ≫ qBar' α = P α ≫ f := fun α ↦ by
    rw [← hq α, Category.assoc]
  have hv' : simplicialJoinInl _ Δ[0] ≫ v ≫ f = Sigma.desc qBar' := by
    rw [← Category.assoc, hv]
    exact Sigma.hom_ext _ _ fun α ↦ by simp [qBar']
  let c' := (simplicialUndercategoryVertexEquiv (Sigma.desc qBar')).symm ⟨v ≫ f, hv'⟩
  have hψ' : IsCoproduct (fun α ↦ rightConePoint (qBar' α))
      ((coproductColimitRightMap qBar').app (op ⦋0⦌) c') := by
    rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, coproductColimitRightMap,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id, Equiv.apply_symm_apply,
      ← Category.assoc]
    exact hψf
  have hφ' := (isInfinityColimit_coproductColimitSpan_iff (fun α ↦ P α ≫ f) qBar' hq' hcf c').2 hψ'
  rw [isInfinityColimit_iff_isColimitDiagram, coproductColimitLeftMap,
    simplicialUndercategoryVertexEquiv_change, Category.comp_id, Equiv.apply_symm_apply,
    ← Category.assoc, hφ] at hφ'
  exact hφ'

/-! ### The skeletal filtration as a relative cell complex -/

/-- The `d`-skeleton of `K`, as a stage of the relative cell complex `∅ ⊆ K`. -/
private abbrev skel (K : SSet.{u}) (d : ℕ) : K.Subcomplex :=
  SSet.skeletonOfMono (⊥ : K.Subcomplex).ι d

private def isInitialSkelZero (K : SSet.{u}) : Limits.IsInitial (skel K 0 : SSet.{u}) :=
  Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso (by simp [skel]))

private theorem skel_eq_top (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] : skel K d = ⊤ :=
  top_le_iff.1 ((skeleton_eq_top_of_hasDimensionLT K d).symm.le.trans
    (SSet.skeleton_le_skeletonOfMono _ d))

/-- The cells attached in degree `d` are nondegenerate simplices of `K`, so there are fewer than
`κ` of them when `K` is `κ`-small. -/
private theorem hasCardinalLT_cell {K : SSet.{u}} {κ : Cardinal.{v}} (hK : HasCardinalLT K.N κ)
    (d : ℕ) : HasCardinalLT (relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d) κ :=
  hK.of_injective (fun c ↦ SSet.N.mk c.simplex c.nonDegenerate) fun c₁ c₂ h ↦ by
    ext
    exact (SSet.S.ext_iff _ _).1 ((SSet.N.ext_iff _ _).1 h)

private instance mono_cellBoundaries (K : SSet.{u}) (d : ℕ) :
    Mono (relativeCellComplexOfMono.l (⊥ : K.Subcomplex).ι d) :=
  (relativeCellComplexOfMono.isPullback _ d).mono_snd_of_mono

/-- Every diagram on the `d`-skeleton of a `κ`-small `K` has a colimit. -/
private theorem exists_isColimitDiagram_skel {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hFin : AdmitsFiniteColimits C) (hC : AdmitsKappaSmallCoproducts C κ)
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (d : ℕ) :
    ∀ q : (skel K d : SSet.{u}) ⟶ C,
      ∃ qBar : simplicialJoin (skel K d : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl _ Δ[0] ≫ qBar = q ∧ IsColimitDiagram qBar := by
  have hFin' := (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hFin
  induction d with
  | zero =>
    intro q
    obtain ⟨c, hc⟩ := (exists_isInfinityColimit_iff_exists_isInitial_of_isInitial
      (isInitialSkelZero K) q).2 hFin'.1
    exact ⟨_, (simplicialUndercategoryVertexEquiv q c).property,
      (isInfinityColimit_iff_isColimitDiagram q c).1 hc⟩
  | succ d ih =>
    intro q
    have hA := hasCardinalLT_cell hK d
    refine exists_isColimitDiagram_of_isPushout
      (relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι d).flip q ?_ (ih _) ?_ hFin'.2
    · exact exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts hC hA
        (fun _ q ↦ hFin (∂Δ[d] : SSet.{u}) q) _
    · exact exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts hC hA
        (fun _ q ↦ exists_isColimitDiagram_stdSimplex d q) _

/-- Colimit diagrams on the `d`-skeleton of a `κ`-small `K` are preserved. -/
private theorem isColimitDiagram_postcomp_skel {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {κ : Cardinal.{v}} (hFin : AdmitsFiniteColimits C)
    (hC : AdmitsKappaSmallCoproducts C κ) {f : C ⟶ D} (hfFin : PreservesFiniteColimits f)
    (hfPush : PreservesPushouts f) (hfC : PreservesKappaSmallCoproducts f κ)
    (hfInit : PreservesInitialObjects f) {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (d : ℕ) :
    ∀ qBar : simplicialJoin (skel K d : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram qBar → IsColimitDiagram (qBar ≫ f) := by
  induction d with
  | zero =>
    intro qBar hqBar
    rw [isColimitDiagram_iff_isInitial_of_isInitial (isInitialSkelZero K)] at hqBar ⊢
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hfInit _ hqBar
  | succ d ih =>
    intro qBar hqBar
    have hA := hasCardinalLT_cell hK d
    refine isColimitDiagram_postcomp_of_isPushout f
      (relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι d).flip qBar hqBar ?_ ?_ ?_
      hfPush
    · obtain ⟨qMid, h₁, h₂⟩ := exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts hC hA
        (fun _ q ↦ hFin (∂Δ[d] : SSet.{u}) q) _
      refine ⟨qMid, h₁, h₂, isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts
        hfC hA (fun _ q ↦ ?_) qMid h₂⟩
      obtain ⟨r, hr, hrc⟩ := hFin (∂Δ[d] : SSet.{u}) q
      exact ⟨r, hr, hrc, hfFin _ r hrc⟩
    · obtain ⟨qLeft, h₁, h₂⟩ := exists_isColimitDiagram_skel hFin hC hK d _
      exact ⟨qLeft, h₁, h₂, ih qLeft h₂⟩
    · obtain ⟨qRight, h₁, h₂⟩ := exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts hC hA
        (fun _ q ↦ exists_isColimitDiagram_stdSimplex d q) _
      refine ⟨qRight, h₁, h₂, isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts
        hfC hA (fun _ q ↦ ?_) qRight h₂⟩
      obtain ⟨r, hr, hrc⟩ := exists_isColimitDiagram_stdSimplex d q
      exact ⟨r, hr, hrc, isColimitDiagram_postcomp_stdSimplex f d r hrc⟩

/-! ### HTT Propositions 4.4.2.6 and 4.4.2.7 for shapes of finite dimension -/

/-- **HTT Proposition 4.4.2.6**, for shapes of finite dimension. If an ∞-category `C` admits
pushouts and `κ`-small coproducts, every diagram indexed by a `κ`-small simplicial set of
finite dimension has a colimit. -/
theorem exists_isColimitDiagram_of_admitsKappaSmallCoproducts_of_hasDimensionLT {C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} (hPush : AdmitsPushouts C)
    (hC : AdmitsKappaSmallCoproducts C κ) {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (d : ℕ)
    [K.HasDimensionLT d] (p : K ⟶ C) :
    ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ pBar = p ∧ IsColimitDiagram pBar := by
  have hFin :=
    admitsFiniteColimits_of_admitsKappaSmallCoproducts hPush hC (pos_of_hasCardinalLT hK)
  let e : (skel K d : SSet.{u}) ≅ K := Subcomplex.eqToIso (skel_eq_top K d) ≪≫ Subcomplex.topIso K
  obtain ⟨qBar, hq, hc⟩ := exists_isColimitDiagram_skel hFin hC hK d (e.hom ≫ p)
  refine ⟨joinMapLeft (Y := (Δ[0] : SSet.{u})) e.inv ≫ qBar, ?_,
    (isColimitDiagram_iff_of_iso e.symm qBar).1 hc⟩
  rw [← Category.assoc, simplicialJoinInl_joinMapLeft, Category.assoc, hq, e.inv_hom_id_assoc]

/-- **HTT Proposition 4.4.2.7**, the "if" direction for shapes of finite dimension. Let `C`
admit pushouts and `κ`-small coproducts. A functor `f : C ⟶ D` of ∞-categories preserving
pushouts and `κ`-small coproducts preserves every colimit diagram indexed by a `κ`-small
simplicial set of finite dimension. -/
theorem isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hPush : AdmitsPushouts C) (hC : AdmitsKappaSmallCoproducts C κ) {f : C ⟶ D}
    (hfPush : PreservesPushouts f) (hfC : PreservesKappaSmallCoproducts f κ) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) (d : ℕ) [K.HasDimensionLT d]
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) := by
  have h0 := pos_of_hasCardinalLT hK
  have hFin := admitsFiniteColimits_of_admitsKappaSmallCoproducts hPush hC h0
  have hfInit := preservesInitialObjects_of_preservesKappaSmallCoproducts hfC h0
  have hfFin := (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    hFin f).2 ⟨hfInit, hfPush⟩
  let e : (skel K d : SSet.{u}) ≅ K := Subcomplex.eqToIso (skel_eq_top K d) ≪≫ Subcomplex.topIso K
  have hq := isColimitDiagram_postcomp_skel hFin hC hfFin hfPush hfC hfInit hK d _
    ((isColimitDiagram_iff_of_iso e pBar).1 hpBar)
  have hcomp : joinMapLeft (Y := (Δ[0] : SSet.{u})) e.inv ≫
      (joinMapLeft (Y := (Δ[0] : SSet.{u})) e.hom ≫ pBar) ≫ f = pBar ≫ f := by
    rw [← Category.assoc, ← Category.assoc, ← joinMapLeft_comp, e.inv_hom_id, joinMapLeft_id,
      Category.id_comp]
  rw [← hcomp]
  exact (isColimitDiagram_iff_of_iso e.symm _).1 hq

/-- **HTT Proposition 4.4.2.6** for `κ = ω`. An ∞-category with pushouts and finite coproducts
admits all colimits of finite diagrams, in the form of `κ`-closedness at `ℵ₀`. As in the printed
proof, this is Corollary 4.4.2.4: the empty coproduct is an initial object. -/
theorem isKappaClosed_aleph0_of_admitsKappaSmallCoproducts {C : SSet.{u}} [C.Quasicategory]
    (hPush : AdmitsPushouts C) (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{v}) :
    IsKappaClosed C Cardinal.aleph0.{v} where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {K} hK p := by
    have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    obtain ⟨pBar, hp, hc⟩ := admitsFiniteColimits_of_admitsKappaSmallCoproducts hPush hC
      Cardinal.aleph0_pos K p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨pBar, hp⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc

end

end HigherToposTheory
