module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter7.NisnevichBinaryDescent
public import HigherToposTheory.Chapter7.NisnevichDistinguishedSquare
public import HigherToposTheory.Chapter7.NisnevichGeometricCover
public import HigherToposTheory.Chapter7.NisnevichMayerVietoris
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafClassPullbackStability
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison

/-!
# The small Nisnevich site and Nisnevich ∞-topos on a Noetherian scheme

For a Noetherian scheme `X : Scheme.{u}`, we show that the category `EtaleQc X` of quasi-compact
étale schemes over `X` is essentially `u`-small (`essentiallySmall_etaleQc`), using Mathlib's
`EssentiallySmall.{u} X.AffineEtale` together with finite Zariski affine open covers and gluing
data (`Scheme.OpenCover.glueMorphisms`).

Transporting the field-lifting Nisnevich Grothendieck topology (`nisnevichEtaleQcTopology X`)
along `equivSmallEtaleQc X : EtaleQc X ≌ SmallEtaleQc X` yields:
- `smallNisnevichTopology X : GrothendieckTopology (SmallEtaleQc X)`
- `nisnevichInfinityTopology X : InfinityGrothendieckTopology (nerve (SmallEtaleQc X))`
- `nisnevichSheaves X : (presheaves (nerve (SmallEtaleQc X))).Subcomplex`
- `isSheafTopos_nisnevichInfinityTopology X : IsSheafTopos (nisnevichInfinityTopology X)`
- `isInfinityTopos_nisnevichSheaves X : IsInfinityTopos.{u, u + 1} (nisnevichSheaves X : SSet.{u + 1})`

We also establish the covering-sieve facts on `EtaleQc X` needed for ∞-sheaf Nisnevich excision
and local surjectivity:
- `bot_mem_nisnevichEtaleQcTopology`: the empty sieve covers `EtaleQc.bot X`.
- `ofTwoArrows_mem_nisnevichEtaleQcTopology`: every Nisnevich distinguished square `(j, p)` covers.
- `separating_ofTwoArrows_mem_nisnevichEtaleQcTopology`: the diagonal and open-overlap arrows
  form a Nisnevich covering sieve on `pullback p p`.
- `nisnevichSkyscraperSheaf` and `isSheaf_nisnevichSkyscraperSheaf`: for any point `x : X`, the
  presheaf `V ↦ {t : Spec(κ(x)) ⟶ V // t ≫ V.hom = X.fromSpecResidueField x} → ULift.{u} Prop`
  is a Nisnevich sheaf of sets.

Source: [HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767)
(April 9, 2017, printed p. 749).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet TopologicalSpace
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.NisnevichBinaryDescent
open HigherToposTheory.NisnevichDistinguishedSquare
open HigherToposTheory.NisnevichGeometricCover
open HigherToposTheory.OrdinarySiteSheaves
open HigherToposTheory.OrdinarySiteInternalTruncation
open scoped Simplicial

universe u

namespace HigherToposTheory.NisnevichSmallSite

noncomputable section

/-! ### Section 1: Essential smallness of `EtaleQc X` -/

section Smallness

variable (X : Scheme.{u})

/-- The underlying affine scheme of an object in `SmallModel X.AffineEtale`. -/
private abbrev smallAffObj (a : SmallModel X.AffineEtale) : X.AffineEtale :=
  (equivSmallModel X.AffineEtale).inverse.obj a

/-- The scheme `Spec R` underlying `a : SmallModel X.AffineEtale`. -/
private abbrev smallAffScheme (a : SmallModel X.AffineEtale) : Scheme.{u} :=
  Scheme.Spec.obj (smallAffObj X a).left

/-- A `u`-small finite Zariski gluing datum from `SmallModel X.AffineEtale`. -/
private structure GlueDatum : Type u where
  n : ℕ
  obj : Fin n → SmallModel X.AffineEtale
  overlap : ∀ i _j : Fin n, (smallAffScheme X (obj i)).Opens
  trans : ∀ i j : Fin n, (overlap i j).toScheme ⟶ (overlap j i).toScheme

/-- Witness that `U : EtaleQc X` is covered by the finite affine family of `d : GlueDatum X`
with the recorded overlap open subschemes and transition morphisms. -/
private structure HasGlueDatum (U : EtaleQc X) (d : GlueDatum X) : Prop where
  cover : ∃ (f : ∀ i : Fin d.n, smallAffScheme X (d.obj i) ⟶ U.scheme),
    (∀ i, IsOpenImmersion (f i)) ∧
    (∀ u : U.scheme, ∃ i, u ∈ Set.range (f i)) ∧
    (∀ i, f i ≫ U.hom = (smallAffObj X (d.obj i)).hom) ∧
    (∀ i j, (d.overlap i j : Set (smallAffScheme X (d.obj i))) = (f i) ⁻¹' (Set.range (f j))) ∧
    (∀ i j, d.trans i j ≫ (d.overlap j i).ι ≫ f j = (d.overlap i j).ι ≫ f i)

/-- Every `U : EtaleQc X` admits a `u`-small finite Zariski gluing datum. -/
private theorem exists_glueDatum (U : EtaleQc X) :
    ∃ d : GlueDatum X, HasGlueDatum X U d := by
  let 𝒰₀ := U.scheme.affineOpenCover
  let 𝒰 := 𝒰₀.openCover.finiteSubcover
  let n : ℕ := Fintype.card 𝒰.I₀
  let eFin : Fin n ≃ 𝒰.I₀ := (Fintype.equivFin 𝒰.I₀).symm
  -- Each member `𝒰.X (eFin i)` is `Spec R_i` and maps étale-ly to `X`.
  let affRing (i : Fin n) : CommRingCat.{u} :=
    𝒰₀.X (𝒰₀.openCover.idx (eFin i).1)
  let f₀ (i : Fin n) : Spec (affRing i) ⟶ U.scheme := 𝒰.f (eFin i)
  have hf₀_open (i : Fin n) : IsOpenImmersion (f₀ i) := 𝒰.map_prop (eFin i)
  have hf₀_et (i : Fin n) : Etale (f₀ i ≫ U.hom) := inferInstance
  let affObj (i : Fin n) : X.AffineEtale :=
    AlgebraicGeometry.Scheme.AffineEtale.mk (f₀ i ≫ U.hom)
  let E := equivSmallModel X.AffineEtale
  let obj (i : Fin n) : SmallModel X.AffineEtale := E.functor.obj (affObj i)
  let isoAff (i : Fin n) : smallAffObj X (obj i) ≅ affObj i := E.unitIso.symm.app (affObj i)
  let eSch (i : Fin n) : smallAffScheme X (obj i) ≅ Spec (affRing i) :=
    { hom := Scheme.Spec.map (isoAff i).hom.left
      inv := Scheme.Spec.map (isoAff i).inv.left
      hom_inv_id := (Scheme.Spec.map_comp (isoAff i).hom.left (isoAff i).inv.left).symm.trans
        ((congrArg Scheme.Spec.map
          (congrArg (fun f : smallAffObj X (obj i) ⟶ smallAffObj X (obj i) ↦ f.left)
            (isoAff i).hom_inv_id)).trans (Scheme.Spec.map_id _))
      inv_hom_id := (Scheme.Spec.map_comp (isoAff i).inv.left (isoAff i).hom.left).symm.trans
        ((congrArg Scheme.Spec.map
          (congrArg (fun f : affObj i ⟶ affObj i ↦ f.left)
            (isoAff i).inv_hom_id)).trans (Scheme.Spec.map_id _)) }
  let g (i : Fin n) : smallAffScheme X (obj i) ⟶ U.scheme := (eSch i).hom ≫ f₀ i
  have hg_open (i : Fin n) : IsOpenImmersion (g i) := by
    have : IsIso (eSch i).hom := Iso.isIso_hom (eSch i)
    have : IsOpenImmersion (f₀ i) := hf₀_open i
    exact inferInstance
  have hg_covers : ∀ u : U.scheme, ∃ i, u ∈ Set.range (g i) := by
    intro u
    obtain ⟨j, x, hx⟩ := 𝒰.exists_eq u
    obtain ⟨i, rfl⟩ := eFin.surjective j
    refine ⟨i, (eSch i).inv x, ?_⟩
    change (f₀ i) ((eSch i).hom ((eSch i).inv x)) = u
    have h2 : (eSch i).hom ((eSch i).inv x) = x := by
      change ((eSch i).inv ≫ (eSch i).hom) x = x
      rw [(eSch i).inv_hom_id]
      rfl
    rw [h2]
    exact hx
  have hg_hom (i : Fin n) : g i ≫ U.hom = (smallAffObj X (obj i)).hom :=
    (Category.assoc (eSch i).hom (f₀ i) U.hom).trans (isoAff i).hom.w
  let overlap (i j : Fin n) : (smallAffScheme X (obj i)).Opens :=
    ⟨(g i) ⁻¹' (Set.range (g j)), (IsOpenImmersion.isOpen_range (g j)).preimage (g i).continuous⟩
  have hRange_ov (i j : Fin n) :
      Set.range ((overlap i j).ι ≫ g i) ⊆ Set.range ((overlap j i).ι ≫ g j) := by
    rintro _ ⟨x, rfl⟩
    have hx : (overlap i j).ι x ∈ overlap i j := (Scheme.Opens.opensRange_ι _).le ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have hy_mem : y ∈ overlap j i := ⟨(overlap i j).ι x, hy.symm⟩
    obtain ⟨y', hy'⟩ := (Scheme.Opens.opensRange_ι (overlap j i)).ge hy_mem
    refine ⟨y', ?_⟩
    change g j ((overlap j i).ι y') = g i ((overlap i j).ι x)
    rw [hy', hy]
  let trans (i j : Fin n) : (overlap i j).toScheme ⟶ (overlap j i).toScheme :=
    IsOpenImmersion.lift ((overlap j i).ι ≫ g j) ((overlap i j).ι ≫ g i) (hRange_ov i j)
  refine ⟨⟨n, obj, overlap, trans⟩, ⟨⟨g, hg_open, hg_covers, hg_hom, fun _ _ ↦ rfl, fun i j ↦ ?_⟩⟩⟩
  exact IsOpenImmersion.lift_fac ((overlap j i).ι ≫ g j) ((overlap i j).ι ≫ g i) (hRange_ov i j)

/-- Two objects of `EtaleQc X` sharing the same `GlueDatum X` are isomorphic in `EtaleQc X`. -/
private theorem nonempty_iso_of_hasGlueDatum {U U' : EtaleQc X} {d : GlueDatum X}
    (hU : HasGlueDatum X U d) (hU' : HasGlueDatum X U' d) :
    Nonempty (U ≅ U') := by
  obtain ⟨f, hf_open, hf_cov, hf_hom, hf_ov, hf_tr⟩ := hU.cover
  obtain ⟨f', hf'_open, hf'_cov, hf'_hom, hf'_ov, hf'_tr⟩ := hU'.cover
  let 𝒰 : U.scheme.OpenCover :=
    { I₀ := Fin d.n
      X := fun i ↦ smallAffScheme X (d.obj i)
      f := f
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hf_cov, hf_open⟩ }
  let 𝒰' : U'.scheme.OpenCover :=
    { I₀ := Fin d.n
      X := fun i ↦ smallAffScheme X (d.obj i)
      f := f'
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hf'_cov, hf'_open⟩ }
  have hCompat : ∀ (i j : Fin d.n),
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ f' i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ f' j := by
    intro i j
    have hRange : Set.range (pullback.fst (f i) (f j)) ⊆ Set.range (d.overlap i j).ι := by
      rintro _ ⟨z, rfl⟩
      have hmem : (pullback.fst (f i) (f j)) z ∈ (d.overlap i j : Set _) := by
        rw [hf_ov i j]
        refine ⟨(pullback.snd (f i) (f j)) z, ?_⟩
        change (pullback.snd (f i) (f j) ≫ f j) z = (pullback.fst (f i) (f j) ≫ f i) z
        rw [pullback.condition]
      exact (Scheme.Opens.opensRange_ι (d.overlap i j)).ge hmem
    let α : pullback (f i) (f j) ⟶ (d.overlap i j).toScheme :=
      IsOpenImmersion.lift (d.overlap i j).ι (pullback.fst (f i) (f j)) hRange
    have hα : α ≫ (d.overlap i j).ι = pullback.fst (f i) (f j) :=
      IsOpenImmersion.lift_fac _ _ _
    have hSnd : α ≫ d.trans i j ≫ (d.overlap j i).ι = pullback.snd (f i) (f j) := by
      have : IsOpenImmersion (f j) := hf_open j
      rw [← cancel_mono (f j), Category.assoc, Category.assoc, hf_tr i j, ← Category.assoc, hα,
        pullback.condition]
    calc pullback.fst (f i) (f j) ≫ f' i
        = (α ≫ (d.overlap i j).ι) ≫ f' i := by rw [hα]
      _ = α ≫ ((d.overlap i j).ι ≫ f' i) := Category.assoc _ _ _
      _ = α ≫ (d.trans i j ≫ (d.overlap j i).ι ≫ f' j) := by rw [hf'_tr i j]
      _ = (α ≫ d.trans i j ≫ (d.overlap j i).ι) ≫ f' j := by simp only [Category.assoc]
      _ = pullback.snd (f i) (f j) ≫ f' j := by rw [hSnd]
  have hCompat' : ∀ (i j : Fin d.n),
      pullback.fst (𝒰'.f i) (𝒰'.f j) ≫ f i = pullback.snd (𝒰'.f i) (𝒰'.f j) ≫ f j := by
    intro i j
    have hRange : Set.range (pullback.fst (f' i) (f' j)) ⊆ Set.range (d.overlap i j).ι := by
      rintro _ ⟨z, rfl⟩
      have hmem : (pullback.fst (f' i) (f' j)) z ∈ (d.overlap i j : Set _) := by
        rw [hf'_ov i j]
        refine ⟨(pullback.snd (f' i) (f' j)) z, ?_⟩
        change (pullback.snd (f' i) (f' j) ≫ f' j) z = (pullback.fst (f' i) (f' j) ≫ f' i) z
        rw [pullback.condition]
      exact (Scheme.Opens.opensRange_ι (d.overlap i j)).ge hmem
    let α : pullback (f' i) (f' j) ⟶ (d.overlap i j).toScheme :=
      IsOpenImmersion.lift (d.overlap i j).ι (pullback.fst (f' i) (f' j)) hRange
    have hα : α ≫ (d.overlap i j).ι = pullback.fst (f' i) (f' j) :=
      IsOpenImmersion.lift_fac _ _ _
    have hSnd : α ≫ d.trans i j ≫ (d.overlap j i).ι = pullback.snd (f' i) (f' j) := by
      have : IsOpenImmersion (f' j) := hf'_open j
      rw [← cancel_mono (f' j), Category.assoc, Category.assoc, hf'_tr i j, ← Category.assoc, hα,
        pullback.condition]
    calc pullback.fst (f' i) (f' j) ≫ f i
        = (α ≫ (d.overlap i j).ι) ≫ f i := by rw [hα]
      _ = α ≫ ((d.overlap i j).ι ≫ f i) := Category.assoc _ _ _
      _ = α ≫ (d.trans i j ≫ (d.overlap j i).ι ≫ f j) := by rw [hf_tr i j]
      _ = (α ≫ d.trans i j ≫ (d.overlap j i).ι) ≫ f j := by simp only [Category.assoc]
      _ = pullback.snd (f' i) (f' j) ≫ f j := by rw [hSnd]
  let F : U.scheme ⟶ U'.scheme := 𝒰.glueMorphisms f' hCompat
  let G : U'.scheme ⟶ U.scheme := 𝒰'.glueMorphisms f hCompat'
  have hFG : F ≫ G = 𝟙 U.scheme := by
    apply 𝒰.hom_ext
    intro i
    rw [Category.comp_id, ← Category.assoc, 𝒰.ι_glueMorphisms, 𝒰'.ι_glueMorphisms]
  have hGF : G ≫ F = 𝟙 U'.scheme := by
    apply 𝒰'.hom_ext
    intro i
    rw [Category.comp_id, ← Category.assoc, 𝒰'.ι_glueMorphisms, 𝒰.ι_glueMorphisms]
  have hFw : F ≫ U'.hom = U.hom := by
    apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, 𝒰.ι_glueMorphisms]
    exact (hf'_hom i).trans (hf_hom i).symm
  have hGw : G ≫ U.hom = U'.hom := by
    apply 𝒰'.hom_ext
    intro i
    rw [← Category.assoc, 𝒰'.ι_glueMorphisms]
    exact (hf_hom i).trans (hf'_hom i).symm
  exact ⟨{
    hom := EtaleQc.homMk F hFw
    inv := EtaleQc.homMk G hGw
    hom_inv_id := EtaleQc.hom_ext hFG
    inv_hom_id := EtaleQc.hom_ext hGF }⟩

/-- `EtaleQc X` is essentially `u`-small for every scheme `X : Scheme.{u}`. -/
instance essentiallySmall_etaleQc : EssentiallySmall.{u} (EtaleQc X) := by
  let I : Type u := { d : GlueDatum X // ∃ U : EtaleQc X, HasGlueDatum X U d }
  let rep : I → EtaleQc X := fun d ↦ d.2.choose
  let S := InducedCategory (EtaleQc X) rep
  let F : S ⥤ EtaleQc X := inducedFunctor rep
  have : F.EssSurj := ⟨fun U ↦ by
    obtain ⟨d, hd⟩ := exists_glueDatum X U
    let idx : I := ⟨d, U, hd⟩
    obtain ⟨e⟩ := nonempty_iso_of_hasGlueDatum X idx.2.choose_spec hd
    exact ⟨idx, ⟨e⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨S, inferInstance, ⟨F.asEquivalence.symm⟩⟩

/-- A `u`-small model of the category `EtaleQc X` of quasi-compact étale schemes over `X`. -/
abbrev SmallEtaleQc (X : Scheme.{u}) : Type u :=
  SmallModel (EtaleQc X)

/-- The canonical equivalence between `EtaleQc X` and its `u`-small model `SmallEtaleQc X`. -/
def equivSmallEtaleQc (X : Scheme.{u}) : EtaleQc X ≌ SmallEtaleQc X :=
  equivSmallModel (EtaleQc X)

end Smallness

/-! ### Section 2: The Nisnevich Grothendieck topology on `EtaleQc X` -/

section Topology

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- The field-lifting Nisnevich Grothendieck topology on `EtaleQc X`: a sieve `S` on `U` is
covering iff every field-valued point `Spec(K) ⟶ U.scheme` lifts through some morphism in `S`. -/
def nisnevichEtaleQcTopology : GrothendieckTopology (EtaleQc X) where
  sieves U := { S | ∀ (K : Type u) (_ : Field K) (t : Spec (.of K) ⟶ U.scheme),
    ∃ (V : EtaleQc X) (p : V ⟶ U), S p ∧ ∃ s : Spec (.of K) ⟶ V.scheme, s ≫ p.hom.left = t }
  top_mem' U K _ t := ⟨U, 𝟙 U, trivial, t, Category.comp_id t⟩
  pullback_stable' U V S f hS K _ t := by
    obtain ⟨W, p, hp, s, hs⟩ := hS K inferInstance (t ≫ f.hom.left)
    refine ⟨EtaleQc.pb f p, EtaleQc.pbFst f p, ?_,
      pullback.lift t s hs.symm, pullback.lift_fst t s hs.symm⟩
    change S (EtaleQc.pbFst f p ≫ f)
    rw [EtaleQc.pb_condition]
    exact S.downward_closed hp _
  transitive' U S hS R hR K _ t := by
    obtain ⟨V, p, hp, s, hs⟩ := hS K inferInstance t
    obtain ⟨W, q, hq, r, hr⟩ := hR hp K inferInstance s
    exact ⟨W, q ≫ p, hq, r, by change r ≫ q.hom.left ≫ p.hom.left = t; rw [← Category.assoc, hr, hs]⟩

/-- The empty sieve covers the empty scheme `EtaleQc.bot X`. -/
theorem bot_mem_nisnevichEtaleQcTopology :
    (⊥ : Sieve (EtaleQc.bot X)) ∈ nisnevichEtaleQcTopology X (EtaleQc.bot X) := by
  intro K _ t
  exact (IsEmpty.false ((initial.to (∅ : Scheme.{u})) (t (IsLocalRing.closedPoint K)))).elim

/-- Every Nisnevich distinguished square `(j : W ⟶ U, p : V ⟶ U)` in `EtaleQc X` generates a
Nisnevich covering sieve on `U`. -/
theorem ofTwoArrows_mem_nisnevichEtaleQcTopology {U W V : EtaleQc X}
    (j : W ⟶ U) (p : V ⟶ U) (hDist : IsNisnevichDistinguished j.hom.left p.hom.left) :
    Sieve.ofTwoArrows j p ∈ nisnevichEtaleQcTopology X U := by
  have : IsOpenImmersion j.hom.left := hDist.openImmersion
  have : IsIso (pullback.snd p.hom.left (closedComplementι j.hom.left)) :=
    hDist.isIso_closedComplement
  intro K _ t
  rcases binary_fieldPoint_lifts_of_closedComplement j.hom.left p.hom.left t with
    ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨W, j, Sieve.le_generate _ _ _ ⟨WalkingPair.left⟩, a, ha⟩
  · exact ⟨V, p, Sieve.le_generate _ _ _ ⟨WalkingPair.right⟩, b, hb⟩

/-- For every Nisnevich distinguished square `(j : W ⟶ U, p : V ⟶ U)` in `EtaleQc X`, the
separating sieve generated by the diagonal `δ p : V ⟶ V ×_U V` and the open self-overlap
`sR j p : W ×_U (V ×_U V) ⟶ V ×_U V` belongs to `nisnevichEtaleQcTopology X`. -/
theorem separating_ofTwoArrows_mem_nisnevichEtaleQcTopology {U W V : EtaleQc X}
    (j : W ⟶ U) (p : V ⟶ U) (hDist : IsNisnevichDistinguished j.hom.left p.hom.left) :
    Sieve.ofTwoArrows (δ p) (sR j p) ∈ nisnevichEtaleQcTopology X (R p) := by
  have : IsOpenImmersion j.hom.left := hDist.openImmersion
  have : Etale p.hom.left := hDist.etale
  have : IsIso (pullback.snd p.hom.left (closedComplementι j.hom.left)) :=
    hDist.isIso_closedComplement
  -- The scheme pullback `pullback p.hom.left p.hom.left` is isomorphic to `(R p).scheme`.
  let eEtale : R p ≅ EtaleQc.pb p p :=
    (limit.isLimit (cospan p p)).conePointUniqueUpToIso (EtaleQc.pbIsLimit p p)
  let eR : (R p).scheme ≅ pullback p.hom.left p.hom.left :=
    { hom := eEtale.hom.hom.left
      inv := eEtale.inv.hom.left
      hom_inv_id := congrArg (fun f : R p ⟶ R p ↦ f.hom.left) eEtale.hom_inv_id
      inv_hom_id := congrArg (fun f : EtaleQc.pb p p ⟶ EtaleQc.pb p p ↦ f.hom.left)
        eEtale.inv_hom_id }
  have heR_fst : eR.hom ≫ pullback.fst p.hom.left p.hom.left = (pullback.fst p p).hom.left := by
    have h1 := (limit.isLimit (cospan p p)).conePointUniqueUpToIso_hom_comp
      (EtaleQc.pbIsLimit p p) WalkingCospan.left
    exact congrArg (fun f : R p ⟶ V ↦ f.hom.left) h1
  have heR_snd : eR.hom ≫ pullback.snd p.hom.left p.hom.left = (pullback.snd p p).hom.left := by
    have h1 := (limit.isLimit (cospan p p)).conePointUniqueUpToIso_hom_comp
      (EtaleQc.pbIsLimit p p) WalkingCospan.right
    exact congrArg (fun f : R p ⟶ V ↦ f.hom.left) h1
  intro K _ t
  let t' : Spec (.of K) ⟶ pullback p.hom.left p.hom.left := t ≫ eR.hom
  let r : (pullback p.hom.left p.hom.left : Scheme.{u}) := t' (IsLocalRing.closedPoint K)
  rcases separating_arrows_cover_points j.hom.left p.hom.left
      (closedComplementι j.hom.left) (range_closedComplementι j.hom.left) r with hDiag | hOpen
  · -- `t'` factors through the open immersion `pullback.diagonal p.hom.left`.
    have hRange : Set.range t' ⊆ Set.range (pullback.diagonal p.hom.left) := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      subst hz
      exact hDiag
    let s : Spec (.of K) ⟶ V.scheme :=
      IsOpenImmersion.lift (pullback.diagonal p.hom.left) t' hRange
    have hs : s ≫ pullback.diagonal p.hom.left = t' := IsOpenImmersion.lift_fac _ _ _
    refine ⟨V, δ p, Sieve.le_generate _ _ _ ⟨WalkingPair.left⟩, s, ?_⟩
    -- Check `s ≫ (δ p).hom.left = t` by composing with `eR.hom` and checking `fst, snd`.
    have hEqR : (s ≫ (δ p).hom.left) ≫ eR.hom = t ≫ eR.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, heR_fst]
        have hfst : (δ p ≫ pullback.fst p p) = 𝟙 V := pullback.lift_fst _ _ rfl
        have hfst_sch : (δ p).hom.left ≫ (pullback.fst p p).hom.left = 𝟙 V.scheme :=
          congrArg (fun f : V ⟶ V ↦ f.hom.left) hfst
        calc (s ≫ (δ p).hom.left) ≫ (pullback.fst p p).hom.left
            = s ≫ ((δ p).hom.left ≫ (pullback.fst p p).hom.left) := Category.assoc _ _ _
          _ = s := by rw [hfst_sch, Category.comp_id]
          _ = (s ≫ pullback.diagonal p.hom.left) ≫ pullback.fst p.hom.left p.hom.left := by
              rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
          _ = t' ≫ pullback.fst p.hom.left p.hom.left := by rw [hs]
      · rw [Category.assoc, heR_snd]
        have hsnd : (δ p ≫ pullback.snd p p) = 𝟙 V := pullback.lift_snd _ _ rfl
        have hsnd_sch : (δ p).hom.left ≫ (pullback.snd p p).hom.left = 𝟙 V.scheme :=
          congrArg (fun f : V ⟶ V ↦ f.hom.left) hsnd
        calc (s ≫ (δ p).hom.left) ≫ (pullback.snd p p).hom.left
            = s ≫ ((δ p).hom.left ≫ (pullback.snd p p).hom.left) := Category.assoc _ _ _
          _ = s := by rw [hsnd_sch, Category.comp_id]
          _ = (s ≫ pullback.diagonal p.hom.left) ≫ pullback.snd p.hom.left p.hom.left := by
              rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          _ = t' ≫ pullback.snd p.hom.left p.hom.left := by rw [hs]
    calc s ≫ (δ p).hom.left
        = ((s ≫ (δ p).hom.left) ≫ eR.hom) ≫ eR.inv := by
            rw [Category.assoc, eR.hom_inv_id, Category.comp_id]
      _ = (t ≫ eR.hom) ≫ eR.inv := congrArg (· ≫ eR.inv) hEqR
      _ = t := by rw [Category.assoc, eR.hom_inv_id, Category.comp_id]
  · -- `t'` factors through the open immersion `selfOverlapOpenMap j.hom.left p.hom.left`.
    have hRange : Set.range t' ⊆ Set.range (selfOverlapOpenMap j.hom.left p.hom.left) := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      subst hz
      exact hOpen
    let s₀ : Spec (.of K) ⟶ pullback j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) :=
      IsOpenImmersion.lift (selfOverlapOpenMap j.hom.left p.hom.left) t' hRange
    have hs₀ : s₀ ≫ pullback.snd j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) = t' :=
      IsOpenImmersion.lift_fac _ _ _
    let a : Spec (.of K) ⟶ W.scheme :=
      s₀ ≫ pullback.fst j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left)
    have ha : a ≫ j.hom.left = t ≫ (pullback.fst p p ≫ p).hom.left := by
      have hCond : pullback.fst j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) ≫
            j.hom.left =
          pullback.snd j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) ≫
            (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) := pullback.condition
      calc a ≫ j.hom.left
          = s₀ ≫ (pullback.fst j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) ≫
              j.hom.left) := Category.assoc _ _ _
        _ = s₀ ≫ (pullback.snd j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left) ≫
              (pullback.fst p.hom.left p.hom.left ≫ p.hom.left)) := congrArg (s₀ ≫ ·) hCond
        _ = (s₀ ≫ pullback.snd j.hom.left (pullback.fst p.hom.left p.hom.left ≫ p.hom.left)) ≫
              pullback.fst p.hom.left p.hom.left ≫ p.hom.left := (Category.assoc _ _ _).symm
        _ = t' ≫ pullback.fst p.hom.left p.hom.left ≫ p.hom.left := congrArg (· ≫ _) hs₀
        _ = t ≫ (eR.hom ≫ pullback.fst p.hom.left p.hom.left) ≫ p.hom.left := by
            simp only [t', Category.assoc]
        _ = t ≫ (pullback.fst p p).hom.left ≫ p.hom.left :=
            congrArg (fun f ↦ t ≫ f ≫ p.hom.left) heR_fst
    -- Lift `(a, t)` to `(pullback j (pullback.fst p p ≫ p)).scheme`.
    let eSEtale : pullback j (pullback.fst p p ≫ p) ≅ EtaleQc.pb j (pullback.fst p p ≫ p) :=
      (limit.isLimit (cospan j (pullback.fst p p ≫ p))).conePointUniqueUpToIso
        (EtaleQc.pbIsLimit j (pullback.fst p p ≫ p))
    let eS : (pullback j (pullback.fst p p ≫ p)).scheme ≅
        pullback j.hom.left (pullback.fst p p ≫ p).hom.left :=
      { hom := eSEtale.hom.hom.left
        inv := eSEtale.inv.hom.left
        hom_inv_id := congrArg (fun f : pullback j (pullback.fst p p ≫ p) ⟶ _ ↦ f.hom.left)
          eSEtale.hom_inv_id
        inv_hom_id := congrArg (fun f : EtaleQc.pb j (pullback.fst p p ≫ p) ⟶ _ ↦ f.hom.left)
          eSEtale.inv_hom_id }
    have heS_snd : eS.hom ≫ pullback.snd j.hom.left (pullback.fst p p ≫ p).hom.left =
        (sR j p).hom.left := by
      have h1 := (limit.isLimit (cospan j (pullback.fst p p ≫ p))).conePointUniqueUpToIso_hom_comp
        (EtaleQc.pbIsLimit j (pullback.fst p p ≫ p)) WalkingCospan.right
      exact congrArg (fun f : pullback j (pullback.fst p p ≫ p) ⟶ R p ↦ f.hom.left) h1
    let s : Spec (.of K) ⟶ (pullback j (pullback.fst p p ≫ p)).scheme :=
      pullback.lift a t ha ≫ eS.inv
    refine ⟨pullback j (pullback.fst p p ≫ p), sR j p,
      Sieve.le_generate _ _ _ ⟨WalkingPair.right⟩, s, ?_⟩
    calc s ≫ (sR j p).hom.left
        = (pullback.lift a t ha ≫ eS.inv) ≫ eS.hom ≫
            pullback.snd j.hom.left (pullback.fst p p ≫ p).hom.left := by rw [heS_snd]
      _ = pullback.lift a t ha ≫ (eS.inv ≫ eS.hom) ≫
            pullback.snd j.hom.left (pullback.fst p p ≫ p).hom.left := by simp only [Category.assoc]
      _ = pullback.lift a t ha ≫ pullback.snd j.hom.left (pullback.fst p p ≫ p).hom.left := by
            rw [Iso.inv_hom_id, Category.id_comp]
      _ = t := pullback.lift_snd a t ha

/-! ### Section 3: The Nisnevich skyscraper sheaf of truth values -/

/-- For a point `x : X`, the presheaf on `EtaleQc X` assigning to `V` the predicates on lifts
`Spec(κ(x)) ⟶_X V` of the residue-field point `X.fromSpecResidueField x`. -/
def nisnevichSkyscraperSheaf (x : X) : (EtaleQc X)ᵒᵖ ⥤ Type u where
  obj V := { t : Spec (X.residueField x) ⟶ V.unop.scheme //
    t ≫ V.unop.hom = X.fromSpecResidueField x } → ULift.{u} Prop
  map {U V} f := TypeCat.ofHom fun φ t ↦
    φ ⟨t.1 ≫ f.unop.hom.left, by rw [Category.assoc, EtaleQc.hom_w f.unop, t.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `nisnevichSkyscraperSheaf X x` is a Nisnevich sheaf of sets on `EtaleQc X`. -/
theorem isSheaf_nisnevichSkyscraperSheaf (x : X) :
    Presheaf.IsSheaf (nisnevichEtaleQcTopology X) (nisnevichSkyscraperSheaf X x) := by
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  intro U S hS fam hCompat
  -- Define the glued predicate `φ` by lifting each `t : Spec(κ(x)) ⟶_X U` along `S`.
  have hLift : ∀ t : { t : Spec (X.residueField x) ⟶ U.scheme //
      t ≫ U.hom = X.fromSpecResidueField x },
      ∃ (V : EtaleQc X) (p : V ⟶ U) (_ : S p)
        (s : { s : Spec (X.residueField x) ⟶ V.scheme // s ≫ V.hom = X.fromSpecResidueField x }),
        s.1 ≫ p.hom.left = t.1 := by
    intro t
    obtain ⟨V, p, hp, s, hs⟩ := hS (X.residueField x) inferInstance t.1
    refine ⟨V, p, hp, ⟨s, ?_⟩, hs⟩
    rw [← EtaleQc.hom_w p, ← Category.assoc, hs, t.2]
  choose V_t p_t hp_t s_t hs_t using hLift
  let φ : (nisnevichSkyscraperSheaf X x).obj (op U) :=
    fun t ↦ (fam (p_t t) (hp_t t) : _ → ULift.{u} Prop) (s_t t)
  -- Helper: any two lifts give the same value by pulling back to `EtaleQc.pb`.
  have hAgree : ∀ {V₁ V₂ : EtaleQc X} (p₁ : V₁ ⟶ U) (hp₁ : S p₁) (p₂ : V₂ ⟶ U) (hp₂ : S p₂)
      (s₁ : { s : Spec (X.residueField x) ⟶ V₁.scheme // s ≫ V₁.hom = X.fromSpecResidueField x })
      (s₂ : { s : Spec (X.residueField x) ⟶ V₂.scheme // s ≫ V₂.hom = X.fromSpecResidueField x }),
      s₁.1 ≫ p₁.hom.left = s₂.1 ≫ p₂.hom.left →
      (fam p₁ hp₁ : _ → ULift.{u} Prop) s₁ = (fam p₂ hp₂ : _ → ULift.{u} Prop) s₂ := by
    intro V₁ V₂ p₁ hp₁ p₂ hp₂ s₁ s₂ heq
    let P := EtaleQc.pb p₁ p₂
    let s₁₂ : Spec (X.residueField x) ⟶ pullback p₁.hom.left p₂.hom.left :=
      pullback.lift s₁.1 s₂.1 heq
    have hs₁₂_fst : s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left = s₁.1 :=
      pullback.lift_fst s₁.1 s₂.1 heq
    have hs₁₂_snd : s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left = s₂.1 :=
      pullback.lift_snd s₁.1 s₂.1 heq
    have hs₁₂_hom : s₁₂ ≫ P.hom = X.fromSpecResidueField x := by
      have h1 : (EtaleQc.pbFst p₁ p₂).hom.left ≫ V₁.hom = P.hom := EtaleQc.hom_w _
      rw [← h1]
      exact (Category.assoc s₁₂ (pullback.fst p₁.hom.left p₂.hom.left) V₁.hom).symm.trans
        ((congrArg (· ≫ V₁.hom) hs₁₂_fst).trans s₁.2)
    have hC := congrFun (hCompat (EtaleQc.pbFst p₁ p₂) (EtaleQc.pbSnd p₁ p₂) hp₁ hp₂
      (EtaleQc.pb_condition p₁ p₂)) ⟨s₁₂, hs₁₂_hom⟩
    change (fam p₁ hp₁ : _ → ULift.{u} Prop) ⟨s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left, _⟩ =
      (fam p₂ hp₂ : _ → ULift.{u} Prop) ⟨s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left, _⟩ at hC
    have hs1_eq : (⟨s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left, by
        rw [hs₁₂_fst]; exact s₁.2⟩ : { s // s ≫ V₁.hom = X.fromSpecResidueField x }) = s₁ :=
      Subtype.ext hs₁₂_fst
    have hs2_eq : (⟨s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left, by
        rw [hs₁₂_snd]; exact s₂.2⟩ : { s // s ≫ V₂.hom = X.fromSpecResidueField x }) = s₂ :=
      Subtype.ext hs₁₂_snd
    rw [hs1_eq, hs2_eq] at hC
    exact hC
  refine ⟨φ, fun V p hp ↦ ?_, fun ψ hψ ↦ ?_⟩
  · funext s
    let t : { t : Spec (X.residueField x) ⟶ U.scheme // t ≫ U.hom = X.fromSpecResidueField x } :=
      ⟨s.1 ≫ p.hom.left, by rw [Category.assoc, EtaleQc.hom_w p, s.2]⟩
    exact hAgree (p_t t) (hp_t t) p hp (s_t t) s (hs_t t)
  · funext t
    have h1 := congrFun (hψ (p_t t) (hp_t t)) (s_t t)
    change (ψ : _ → ULift.{u} Prop) ⟨(s_t t).1 ≫ (p_t t).hom.left, _⟩ =
      (fam (p_t t) (hp_t t) : _ → ULift.{u} Prop) (s_t t) at h1
    simpa only [hs_t t] using h1

/-! ### Section 4: The small Nisnevich ∞-topos `nisnevichSheaves X` -/

/-- The Nisnevich Grothendieck topology on the `u`-small site `SmallEtaleQc X`. -/
def smallNisnevichTopology : GrothendieckTopology (SmallEtaleQc X) :=
  (equivSmallEtaleQc X).inverse.inducedTopology (nisnevichEtaleQcTopology X)

/-- The ∞-Grothendieck topology on `nerve (SmallEtaleQc X)` induced by `smallNisnevichTopology X`. -/
def nisnevichInfinityTopology : InfinityGrothendieckTopology (nerve (SmallEtaleQc X)) :=
  (infinityGrothendieckTopologyNerveEquiv (SmallEtaleQc X)).symm (smallNisnevichTopology X)

/-- The ∞-category of Nisnevich sheaves of spaces on `X`,
`Shv_Nis(X) := SiteSheaves.sheavesOnSite (nisnevichInfinityTopology X)`. -/
abbrev nisnevichSheaves : (presheaves (nerve (SmallEtaleQc X))).Subcomplex :=
  SiteSheaves.sheavesOnSite (nisnevichInfinityTopology X)

end Topology

/-- General helper: every small ∞-site `(C, J)` satisfies `IsSheafTopos J` by HTT Prop. 6.2.2.7. -/
theorem isSheafTopos_of_infinityGrothendieckTopology {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    HomotopyCategorySheaves.IsSheafTopos J := by
  have hPair := isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves J
  have hEq : siteSheaves J = SiteSheaves.sheavesOnSite J := siteSheaves_eq_sheavesOnSite J
  obtain ⟨L, hL, hSat⟩ := hPair.1
  have hLex : IsLeftExact L :=
    (isLeftExact_iff_isPullbackStable_invertedArrows L (presheaves_hasFiniteLimits C)
      (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL)).2 hSat.pullbackStable
  have hGeomSite : IsGeometricMorphism (siteSheaves J).ι := ⟨L, hL, hLex⟩
  refine ⟨hEq ▸ hPair.2, ?_⟩
  rw [← hEq]
  exact hGeomSite

/-- `nisnevichInfinityTopology X` satisfies `IsSheafTopos` (HTT Proposition 6.2.2.7). -/
theorem isSheafTopos_nisnevichInfinityTopology (X : Scheme.{u}) [IsLocallyNoetherian X] :
    HomotopyCategorySheaves.IsSheafTopos (nisnevichInfinityTopology X) :=
  isSheafTopos_of_infinityGrothendieckTopology (nisnevichInfinityTopology X)

/-- `nisnevichSheaves X` is an ∞-topos (HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_nisnevichSheaves (X : Scheme.{u}) [IsLocallyNoetherian X] :
    IsInfinityTopos.{u, u + 1} (nisnevichSheaves X : SSet.{u + 1}) :=
  (isSheafTopos_nisnevichInfinityTopology X).isInfinityTopos

end

end HigherToposTheory.NisnevichSmallSite
