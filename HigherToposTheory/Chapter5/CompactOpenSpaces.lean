module

public import HigherToposTheory.Chapter5.CompactOpenObjects
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import HigherToposTheory.Chapter4.FilteredPointedRightCones
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.CategoryTheory.Limits.Types.Filtered
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Compact opens in the ∞-category of opens

[HTT Example 5.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414),
April 2017, printed p. 396. The source nerve is raised to the universe
of the Book's `spaces`, and the test uses all filtered simplicial shapes
in that universe. A diagram in a thin category factors cofinally through the
poset of its vertex values. Reindexing along this map identifies the
original cocone of opens and its image of discrete Kan complexes with
the corresponding ordinary cocones.

The represented left fibration is the original undercategory projection.
Its identification with the relative nerve compares the whole diagrams,
and the mounted right mapping-space isomorphism identifies their values
with the discrete ordinary Hom.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open RelativeNerve
open LeanFormalizations.Quasicategories (uliftJoinStdIso uliftJoinStdIso_inl
  uliftJoinExtensionsIso fullyFaithfulSSetULift)

private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- The covariant Hom of an open as a strict diagram of simplicial sets. -/
abbrev openHomDiagram {X : Type u} [TopologicalSpace X] (U : Opens X) :
    Opens X ⥤ SSet.{u} :=
  coyoneda.obj (op U) ⋙ SimplicialObject.const (Type u)

/-- The space-valued covariant Hom of an open, using constant Kan complexes. -/
def liftedOpenCorepresentable {X : Type u} [TopologicalSpace X] (U : Opens X) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)) ⟶ spaces.{u} :=
  strictKanDiagramNerve (openHomDiagram U) (fun V ↦ (discreteKan (U ⟶ V)).property)


private def label {D : Type u} [SmallCategory D] {K : SSet.{u}}
    (p : K ⟶ nerve D) (x : K _⦋0⦌) : D :=
  nerveEquiv (p.app (op ⦋0⦌) x)

private theorem nerveMap_eq_of_labels {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    {K : SSet.{u}} {p q : K ⟶ nerve D}
    (h : ∀ x, label p x = label q x) : p = q := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  ·
    let a := SimplexCategory.const ⦋0⦌ d.unop i
    have hv (f : K ⟶ nerve D) :
        label f (K.map a.op x) = (f.app d x).obj i := by
      exact congrArg nerveEquiv (NatTrans.naturality_apply f a.op x)
    rw [← hv p, ← hv q]
    exact h _

private theorem cone_eq_of_base_apex {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    {K : SSet.{u}} {p q : simplicialRightCone K ⟶ nerve D}
    (h : simplicialRightConeDiagram.app K ≫ p = simplicialRightConeDiagram.app K ≫ q)
    (h' : simplicialRightConePoint.app K ≫ p = simplicialRightConePoint.app K ≫ q) : p = q := by
  apply nerveMap_eq_of_labels
  intro x
  rcases simplicialJoin_vertex_mem_range K Δ[0] x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg (fun f ↦ label f y) h
  · exact congrArg (fun f ↦ label f y) h'

private def coneLeg {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialRightConeFunctor.map (SSet.const x)

set_option backward.isDefEq.respectTransparency false in
private theorem coneLeg_source {K : SSet.{u}} (x : K _⦋0⦌) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ coneLeg x = SSet.const x ≫ simplicialRightConeDiagram.app K := by
  rw [coneLeg, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact ((simplicialRightConeDiagram.{u}).naturality (SSet.const x)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coneLeg_target {K : SSet.{u}} (x : K _⦋0⦌) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ coneLeg x = simplicialRightConePoint.app K := by
  rw [coneLeg, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact ((simplicialRightConePoint.{u}).naturality (SSet.const x)).symm

private def coneHom {D : Type u} [SmallCategory D] {K : SSet.{u}}
    (q : simplicialRightCone K ⟶ nerve D) (x : K _⦋0⦌) :
    label (simplicialRightConeDiagram.app K ≫ q) x ⟶ label q (simplicialRightConeVertex K) := by
  let e := SSet.yonedaEquiv (coneLeg x ≫ q)
  have hs : e.obj 0 = label (simplicialRightConeDiagram.app K ≫ q) x := by
    change nerveEquiv ((nerve D).δ 1 e) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLeg_source,
      Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have ht : e.obj 1 = label q (simplicialRightConeVertex K) := by
    change nerveEquiv ((nerve D).δ 0 e) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLeg_target,
      SSet.yonedaEquiv_comp]
    rfl
  exact eqToHom hs.symm ≫ e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom ht

private theorem chain_vertex_label {D : Type u} [SmallCategory D]
    {K : SSet.{u}} (p : K ⟶ nerve D) {d : SimplexCategoryᵒᵖ} (s : K.obj d)
    (i : Fin (d.unop.len + 1)) :
    label p (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op s) = (p.app d s).obj i :=
  congrArg (nerveEquiv (C := D))
    (NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ d.unop i).op s)

private abbrev underProjection {D : Type u} [SmallCategory D] (a : D) :=
  simplicialUndercategoryProjection (SSet.const (nerveVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve D)

private theorem underProjection_probe_injective {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    (a : D) (n : ℕ) :
    Function.Injective (fun f : (Δ[n] : SSet.{u}) ⟶ _ ↦ f ≫ underProjection a) := by
  intro f g h
  apply (nerveUndercategoryHomEquiv a n).injective
  apply Subtype.ext
  have htail := congrArg SSet.yonedaEquiv h
  simp only [underProjection, nerveUndercategoryHomEquiv_projection] at htail
  exact ComposableArrows.ext_succ
    ((nerveUndercategoryHomEquiv a n f).property.trans
      (nerveUndercategoryHomEquiv a n g).property.symm) htail (Subsingleton.elim _ _)

private theorem mono_underProjection {D : Type u} [SmallCategory D] [Quiver.IsThin D] (a : D) :
    Mono (underProjection a) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.mono_iff_injective _).2
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply underProjection_probe_injective
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h

private theorem underProjection_app_range {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    (a : D) {d : SimplexCategoryᵒᵖ} (s : (nerve D).obj d) :
    s ∈ Set.range ((underProjection a).app d) ↔ Nonempty (a ⟶ s.obj 0) := by
  obtain ⟨⟨n⟩⟩ := d
  constructor
  · rintro ⟨x, rfl⟩
    let f := SSet.yonedaEquiv.symm x
    let c := (nerveUndercategoryHomEquiv a n f)
    have htail : c.val.δ₀ = (underProjection a).app (op ⦋n⦌) x := by
      rw [← nerveUndercategoryHomEquiv_projection a n f, SSet.yonedaEquiv_comp]
      exact congrArg ((underProjection a).app _) (Equiv.apply_symm_apply _ x)
    exact ⟨eqToHom c.property.symm ≫ c.val.map (homOfLE (by
      show (0 : Fin (n + 2)) ≤ (1 : Fin (n + 2))
      simp)) ≫ eqToHom (Functor.congr_obj htail 0)⟩
  · rintro ⟨f⟩
    let v := (nerveUndercategoryHomEquiv a n).symm ⟨s.precomp f, rfl⟩
    refine ⟨SSet.yonedaEquiv v, ?_⟩
    rw [← SSet.yonedaEquiv_comp, nerveUndercategoryHomEquiv_projection]
    exact congrArg (fun t ↦ t.val.δ₀)
      ((nerveUndercategoryHomEquiv a n).apply_symm_apply ⟨s.precomp f, rfl⟩)

private abbrev upperSupport {D : Type u} [SmallCategory D] {K : SSet.{u}}
    (p : K ⟶ nerve D) (a : D) : K.Subcomplex :=
  { obj := fun d ↦ {s | ∀ v : ⦋0⦌ ⟶ d.unop, Nonempty (a ⟶ label p (K.map v.op s))}
    map := by
      intro d e f s hs v
      rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
      exact hs (v ≫ f.unop) }

private theorem upperSupport_eq_preimage {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    {K : SSet.{u}} (p : K ⟶ nerve D) (a : D) :
    upperSupport p a = (SSet.Subcomplex.range (underProjection a)).preimage p := by
  ext d s
  change (∀ v : ⦋0⦌ ⟶ d.unop, Nonempty (a ⟶ label p (K.map v.op s))) ↔
    p.app d s ∈ Set.range ((underProjection a).app d)
  rw [underProjection_app_range]
  constructor
  · intro h
    exact (chain_vertex_label p s 0) ▸ h (SimplexCategory.const _ _ 0)
  · rintro ⟨f⟩ v
    have hv : v = SimplexCategory.const ⦋0⦌ d.unop (v.toOrderHom 0) :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [hv, chain_vertex_label]
    exact ⟨f ≫ (p.app d s).map (homOfLE (Fin.zero_le _))⟩

private def underPullbackIso {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    {K : SSet.{u}} (p : K ⟶ nerve D) (a : D) :
    (upperSupport p a : SSet.{u}) ≅ pullback p (underProjection a) := by
  letI := mono_underProjection a
  let t := SSet.Subcomplex.toRange (underProjection a)
  letI : IsIso t := by infer_instance
  let S := SSet.Subcomplex.range (underProjection a)
  have h : IsPullback (S.fromPreimage p) (S.preimage p).ι S.ι p := by
    apply IsPullback.of_forall_isPullback_app
    intro d
    rw [Types.isPullback_iff]
    refine ⟨rfl, fun x y e ↦ Subtype.ext e.2, fun y x e ↦ ?_⟩
    change y.val = p.app d x at e
    have hx : x ∈ (S.preimage p).obj d := by
      change p.app d x ∈ S.obj d
      exact e ▸ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext e.symm, rfl⟩
  let h' : IsPullback (S.fromPreimage p ≫ inv t) (S.preimage p).ι (underProjection a) p :=
    h.of_iso (Iso.refl _) (asIso t).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [t, S])
      (by simp)
  exact eqToIso (congrArg SSet.Subcomplex.toSSet (upperSupport_eq_preimage p a)) ≪≫
    h'.flip.isoPullback

private theorem upperSupport_vertex {D : Type u} [SmallCategory D] {K : SSet.{u}}
    (p : K ⟶ nerve D) (a : D) (x : K _⦋0⦌) :
    x ∈ (upperSupport p a).obj (op ⦋0⦌) ↔ Nonempty (a ⟶ label p x) := by
  change (∀ v : ⦋0⦌ ⟶ ⦋0⦌, Nonempty (a ⟶ label p (K.map v.op x))) ↔ _
  simp only [show ∀ v : ⦋0⦌ ⟶ ⦋0⦌, v = 𝟙 _ from fun _ ↦ Subsingleton.elim _ _,
    op_id, forall_const]
  have h : K.map (𝟙 (op ⦋0⦌)) x = x := by simp
  rw [h]

private theorem upperSupport_range {D : Type u} [SmallCategory D] {K T : SSet.{u}}
    (p : K ⟶ nerve D) (a : D) (f : T ⟶ K)
    (h : ∀ x : T _⦋0⦌, Nonempty (a ⟶ label (f ≫ p) x)) :
    SSet.Subcomplex.range f ≤ upperSupport p a := by
  rintro d _ ⟨s, rfl⟩ v
  rw [← NatTrans.naturality_apply f]
  exact h (T.map v.op s)

private theorem finiteConeWithVertex {K T : SSet.{u}} (hK : IsFiltered K) (hT : T.Finite)
    (f : T ⟶ K) (x : K _⦋0⦌) :
    ∃ q : simplicialRightCone T ⟶ K, simplicialRightConeDiagram.app T ≫ q = f ∧
      ∃ qx : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ K,
        simplicialRightConeDiagram.app Δ[0] ≫ qx = SSet.const x ∧
        simplicialRightConePoint.app T ≫ q = simplicialRightConePoint.app Δ[0] ≫ qx := by
  let := hT
  let P := T ⨿ (Δ[0] : SSet.{u})
  let i : T ⟶ P := coprod.inl
  let j : (Δ[0] : SSet.{u}) ⟶ P := coprod.inr
  obtain ⟨q, hq⟩ := ((isFiltered_iff K).1 hK).2
    (show P.Finite from inferInstance) (coprod.desc f (SSet.const x))
  refine ⟨simplicialRightConeFunctor.map i ≫ q, ?_,
    simplicialRightConeFunctor.map j ≫ q, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq]
    exact coprod.inl_desc _ _
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq]
    exact coprod.inr_desc _ _
  · rw [← Category.assoc, ← Category.assoc, ← simplicialRightConePoint.naturality,
      ← simplicialRightConePoint.naturality]
    rfl

private theorem weaklyContractible_upperSupport {K : SSet.{u}} {D : Type u} [SmallCategory D]
    (p : K ⟶ nerve D) (hK : IsFiltered K) (a : D)
    (x : K _⦋0⦌) (hx : Nonempty (a ⟶ label p x)) :
    IsWeaklyContractible (upperSupport p a : SSet.{u}) := by
  let A := upperSupport p a
  apply isWeaklyContractible_of_extend_simplicialRightCone
  intro T hT f
  obtain ⟨q, hq, qx, hqx, hpt⟩ := finiteConeWithVertex hK hT (f ≫ A.ι) x
  have hp : Nonempty (a ⟶ label (q ≫ p) (simplicialRightConeVertex T)) := by
    have hd : label (simplicialRightConeDiagram.app Δ[0] ≫ qx ≫ p)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = label p x := by
      rw [← Category.assoc, hqx]
      unfold label
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have he : label (q ≫ p) (simplicialRightConeVertex T) =
        label (qx ≫ p) (simplicialRightConeVertex Δ[0]) := by
      have hw := congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ p)) hpt
      simpa only [simplicialRightConeVertex, label, Category.assoc, SSet.yonedaEquiv_comp] using
        congrArg (nerveEquiv (C := D)) hw
    rw [he]
    obtain ⟨e⟩ := hx
    exact ⟨e ≫ eqToHom hd.symm ≫ coneHom (qx ≫ p) _⟩
  have hr := upperSupport_range p a q (by
    intro y
    rcases simplicialJoin_vertex_mem_range T Δ[0] y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · change Nonempty (a ⟶ label ((simplicialRightConeDiagram.app T ≫ q) ≫ p) z)
      rw [hq]
      exact (upperSupport_vertex p a _).1 (f.app (op ⦋0⦌) z).property
    · have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := SSet.stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
      subst z
      exact hp)
  refine ⟨SSet.Subcomplex.lift q hr, (cancel_mono A.ι).1 ?_⟩
  rwa [Category.assoc, SSet.Subcomplex.lift_ι]

private theorem isCofinal_of_surjective_labels {K : SSet.{u}} {D : Type u}
    [SmallCategory D] [Quiver.IsThin D] (p : K ⟶ nerve D) (hK : IsFiltered K)
    (hp : Function.Surjective (label p)) : IsCofinal p := by
  apply (isCofinal_iff_isWeaklyContractible_pullback p).2
  intro d
  let a := nerveEquiv d
  have hd : nerveVertex a = d := nerveEquiv.symm_apply_apply _
  rw [← hd]
  obtain ⟨x, hx⟩ := hp a
  exact (isWeaklyContractible_iff_of_iso (underPullbackIso p a)).1
    (weaklyContractible_upperSupport p hK a x ⟨eqToHom hx.symm⟩)


private def liftCone {K D : SSet.{u}} (q : simplicialRightCone K ⟶ D) :
    simplicialRightCone (L.obj K) ⟶ L.obj D :=
  (uliftJoinStdIso K ⦋0⦌).inv ≫ L.map q

set_option backward.isDefEq.respectTransparency false in
private theorem liftCone_base {K D : SSet.{u}} (q : simplicialRightCone K ⟶ D) :
    simplicialRightConeDiagram.app (L.obj K) ≫ liftCone q =
      L.map (simplicialRightConeDiagram.app K ≫ q) := by
  have h : L.map (simplicialRightConeDiagram.app K) ≫ (uliftJoinStdIso K ⦋0⦌).hom =
      simplicialRightConeDiagram.app (L.obj K) := uliftJoinStdIso_inl K ⦋0⦌
  rw [liftCone, ← h, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftCone_point {K D : SSet.{u}} (q : simplicialRightCone K ⟶ D) :
    simplicialRightConePoint.app (L.obj K) ≫ liftCone q =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        L.map (simplicialRightConePoint.app K ≫ q) := by
  let i := LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋0⦌
  let j := LeanFormalizations.Quasicategories.uliftJoinIso.{u, u + 1} K (Δ[0] : SSet.{u})
  have h : simplicialRightConePoint.app (L.obj K) ≫ (uliftJoinStdIso K ⦋0⦌).inv =
      i.inv ≫ L.map (simplicialRightConePoint.app K) := by
    unfold uliftJoinStdIso
    rw [Iso.trans_inv]
    calc
      _ = (i.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (L.obj K)
          (L.obj (Δ[0] : SSet.{u}))) ≫ j.inv :=
        congrArg (· ≫ j.inv)
          (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (L.obj K)) i.inv)
      _ = _ := by
        rw [Category.assoc, ← LeanFormalizations.Quasicategories.uliftJoinIso_inr,
          Category.assoc, show (LeanFormalizations.Quasicategories.uliftJoinIso K
            (Δ[0] : SSet.{u})).hom ≫ j.inv = 𝟙 _ from j.hom_inv_id, Category.comp_id]
        rfl
  rw [liftCone, ← Category.assoc, h, Category.assoc, Functor.map_comp]

/-- Raise the index and target of an ordinary cocone, keeping its original legs. -/
def raisedOrdinaryCocone {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cocone F) : Cocone (asSmallLift.{u, u, u + 1} F) :=
  (AsSmall.up.mapCocone c).whisker AsSmall.down

private theorem raisedOrdinaryCocone_isColimit_iff {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cocone F) :
    Nonempty (IsColimit (raisedOrdinaryCocone c)) ↔ Nonempty (IsColimit c) := by
  let eI : AsSmall.{u + 1} I ≌ I := AsSmall.equiv.symm
  let eD : D ≌ AsSmall.{u + 1} D := AsSmall.equiv
  let : (AsSmall.up (C := D) : D ⥤ AsSmall.{u + 1} D).IsEquivalence := eD.isEquivalence_functor
  constructor
  · rintro ⟨h⟩
    exact ⟨isColimitOfReflects eD.functor (IsColimit.ofWhiskerEquivalence eI h)⟩
  · rintro ⟨h⟩
    exact ⟨(isColimitOfPreserves eD.functor h).whiskerEquivalence eI⟩

private theorem thin_asSmall (D : Type u) [SmallCategory D] [Quiver.IsThin D] :
    Quiver.IsThin (AsSmall.{u + 1} D) :=
  fun _ _ ↦ ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftCone_nerveCoconeDiagram {I D : Type u} [SmallCategory I] [SmallCategory D]
    [Quiver.IsThin D] {F : I ⥤ D} (c : Cocone F) :
    liftCone (nerveCoconeDiagram c) ≫ (nerveAsSmallIso.{u, u, u + 1} D).hom =
      simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).hom ≫
        nerveCoconeDiagram (raisedOrdinaryCocone c) := by
  let := thin_asSmall D
  apply cone_eq_of_base_apex
  · have h : simplicialRightConeDiagram.app (nerve I) ≫ nerveCoconeDiagram c = nerveMap F :=
      nerveCoconeDiagram_inl c
    have h' : simplicialRightConeDiagram.app (nerve (AsSmall.{u + 1} I)) ≫
        nerveCoconeDiagram (raisedOrdinaryCocone c) = nerveMap (asSmallLift F) :=
      nerveCoconeDiagram_inl _
    erw [← Category.assoc, liftCone_base, h, ← Category.assoc,
      ← simplicialRightConeDiagram.naturality, Category.assoc, h']
    exact nerveAsSmallIso_naturality F
  · have h : simplicialRightConePoint.app (nerve I) ≫ nerveCoconeDiagram c = _ :=
      nerveCoconeDiagram_inr c
    have h' : simplicialRightConePoint.app (nerve (AsSmall.{u + 1} I)) ≫
        nerveCoconeDiagram (raisedOrdinaryCocone c) = _ := nerveCoconeDiagram_inr _
    erw [← Category.assoc, liftCone_point, h, ← Category.assoc,
      ← simplicialRightConePoint.naturality]
    rw [show ((Functor.const SSet.{u + 1}).obj (Δ[0] : SSet.{u + 1})).map
      (nerveAsSmallIso.{u, u, u + 1} I).hom = 𝟙 _ from rfl]
    erw [Category.id_comp, h']
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl


private theorem nerveCoconeDiagram_apex {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cocone F) :
    label (nerveCoconeDiagram c) (simplicialRightConeVertex (nerve I)) = c.pt := by
  have h : simplicialRightConePoint.app (nerve I) ≫ nerveCoconeDiagram c = _ :=
    nerveCoconeDiagram_inr c
  have hv := congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)) h
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
  exact (congrArg nerveEquiv hv).trans (nerveEquiv.apply_symm_apply _)

private theorem nerveCoconeDiagram_base {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cocone F) :
    simplicialRightConeDiagram.app (nerve I) ≫ nerveCoconeDiagram c = nerveMap F :=
  nerveCoconeDiagram_inl c

private theorem nerveCoconeDiagram_eq {I D : Type u} [SmallCategory I] [SmallCategory D]
    [Quiver.IsThin D] {F : I ⥤ D} (c : Cocone F) :
    ∀ (G : OrdinaryRightCone I ⥤ D), OrdinaryRightCone.incl I ⋙ G = F →
      G.obj (OrdinaryRightCone.apex I) = c.pt →
      (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap G = nerveCoconeDiagram c := by
  intro G hG hpt
  apply cone_eq_of_base_apex
  · rw [← Category.assoc, OrdinaryRightCone.nerveIso_inv_base, nerveCoconeDiagram_base]
    exact congrArg nerveMap hG
  · rw [← Category.assoc, OrdinaryRightCone.nerveIso_inv_apex]
    have h : simplicialRightConePoint.app (nerve I) ≫ nerveCoconeDiagram c = _ :=
      nerveCoconeDiagram_inr c
    erw [h]
    apply SSet.yonedaEquiv.injective
    erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ hpt

private def functorOfNerve {K : SSet.{u}} {D : Type u} [SmallCategory D]
    (p : K ⟶ nerve D) : K.HomotopyCategory ⥤ D :=
  ((nerveAdjunction.homEquiv K (Cat.of D)).symm p).toFunctor

private theorem nerveMap_functorOfNerve {K : SSet.{u}} {D : Type u} [SmallCategory D]
    (p : K ⟶ nerve D) :
    nerveAdjunction.unit.app K ≫ nerveMap (functorOfNerve p) = p := by
  exact ((nerveAdjunction.homEquiv_unit K (Cat.of D)
    ((nerveAdjunction.homEquiv K (Cat.of D)).symm p)).symm).trans
    ((nerveAdjunction.homEquiv K (Cat.of D)).apply_symm_apply p)

private theorem functorOfNerve_obj {K : SSet.{u}} {D : Type u} [SmallCategory D]
    (p : K ⟶ nerve D) (x : K _⦋0⦌) : (functorOfNerve p).obj (SSet.HomotopyCategory.mk x) = label p x := by
  rw [← nerveAdjunction_unit_vertex x]
  exact congrArg (fun f ↦ label f x) (nerveMap_functorOfNerve p)

section Image

variable {D : Type u} [PartialOrder D] {K : SSet.{u + 1}}

private abbrev adjoinUniverse (D : Type u) [SmallCategory D] := AsSmall.{u + 1} D
private abbrev nerveLift (D : Type u) [SmallCategory D] := nerveAsSmallIso.{u, u, u + 1} D

private def imageIndex (p : K ⟶ nerve (adjoinUniverse D)) : Set D :=
  Set.range (fun x : K _⦋0⦌ ↦ AsSmall.down.obj (label p x))

private def imageInclusion (p : K ⟶ nerve (adjoinUniverse D)) : imageIndex p ⥤ D :=
  (show Monotone (Subtype.val : imageIndex p → D) from fun _ _ h ↦ h).functor

private def functorToImage (p : K ⟶ nerve (adjoinUniverse D)) :
    K.HomotopyCategory ⥤ adjoinUniverse (imageIndex p) := by
  exact {
  obj := fun x ↦ ⟨⟨AsSmall.down.obj ((functorOfNerve p).obj x), by
    obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
    exact ⟨v, congrArg AsSmall.down.obj (functorOfNerve_obj p v).symm⟩⟩⟩
  map := fun f ↦ ⟨(functorOfNerve p).map f |>.down⟩
  map_id := fun _ ↦ ULift.ext (Subsingleton.elim _ _)
  map_comp := fun _ _ ↦ ULift.ext (Subsingleton.elim _ _) }

private def mapToImage (p : K ⟶ nerve (adjoinUniverse D)) :
    K ⟶ nerve (adjoinUniverse (imageIndex p)) :=
  nerveAdjunction.unit.app K ≫ nerveMap (functorToImage p)

private theorem mapToImage_surjective (p : K ⟶ nerve (adjoinUniverse D)) :
    Function.Surjective (label (mapToImage p)) := by
  rintro ⟨⟨_, v, rfl⟩⟩
  refine ⟨v, ULift.ext (Subtype.ext ?_)⟩
  change AsSmall.down.obj ((functorOfNerve p).obj
      (nerveEquiv ((nerveAdjunction.unit.app K).app (op ⦋0⦌) v))) = _
  rw [nerveAdjunction_unit_vertex, functorOfNerve_obj]

private theorem mapToImage_comp (p : K ⟶ nerve (adjoinUniverse D)) :
    mapToImage p ≫ nerveMap (asSmallLift.{u, u, u + 1} (imageInclusion p)) = p := by
  calc
    _ = nerveAdjunction.unit.app K ≫ nerveMap (functorOfNerve p) := by
      unfold mapToImage
      erw [Category.assoc]
    _ = p := nerveMap_functorOfNerve p

private theorem mapToImage_cofinal (p : K ⟶ nerve (adjoinUniverse D)) (hK : IsFiltered K) :
    IsCofinal (mapToImage p) := by
  let := thin_asSmall (imageIndex p)
  exact isCofinal_of_surjective_labels _ hK (mapToImage_surjective p)

private theorem imageIndex_filtered (p : K ⟶ nerve (adjoinUniverse D)) (hK : IsFiltered K) :
    CategoryTheory.IsFiltered (imageIndex p) := by
  obtain ⟨v⟩ := hK.isWeaklyContractible.nonempty
  let : Nonempty (imageIndex p) := ⟨⟨_, ⟨v, rfl⟩⟩⟩
  let : IsDirectedOrder (imageIndex p) := ⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    obtain ⟨q, hq, qx, hqx, he⟩ :=
      finiteConeWithVertex hK (inferInstance : (Δ[0] : SSet.{u + 1}).Finite) (SSet.const x) y
    let z := simplicialRightConeVertex (Δ[0] : SSet.{u + 1})
    let z' := q.app (op ⦋0⦌) z
    have hpt : qx.app (op ⦋0⦌) z = z' := by
      have e := congrArg (SSet.yonedaEquiv (X := K) (n := ⦋0⦌)) he
      simpa only [SSet.yonedaEquiv_comp, simplicialRightConeVertex, z, z'] using e.symm
    refine ⟨⟨_, ⟨z', rfl⟩⟩, ?_, ?_⟩
    · change AsSmall.down.obj (label p x) ≤ AsSmall.down.obj (label p z')
      have f := coneHom (q ≫ p) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
      rw [← Category.assoc, hq] at f
      have hs : label (SSet.const x ≫ p) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) =
          label p x := by
        unfold label
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]
      exact leOfHom (AsSmall.down.map (eqToHom hs.symm ≫ f))
    · change AsSmall.down.obj (label p y) ≤ AsSmall.down.obj (label p z')
      have f := coneHom (qx ≫ p) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
      rw [← Category.assoc, hqx] at f
      have hs : label (SSet.const y ≫ p) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) =
          label p y := by
        unfold label
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]
      have hh : label (qx ≫ p) z = label p z' := congrArg (label p) hpt
      exact leOfHom (AsSmall.down.map (eqToHom hs.symm ≫ f ≫ eqToHom hh))⟩
  infer_instance

end Image


/-- The Book's nerve of the ordinary opens, in the ambient universe of spaces.
Its simplices are the same chains as in the small nerve, with their universe raised. -/
abbrev opensNerve (X : Type u) [TopologicalSpace X] : SSet.{u + 1} :=
  nerve (AsSmall.{u + 1} (Opens X))

/-- The corepresentable functor on the Book nerve of opens. -/
def openCorepresentable {X : Type u} [TopologicalSpace X] (U : Opens X) :
    opensNerve X ⟶ spaces.{u} :=
  (nerveAsSmallIso.{u, u, u + 1} (Opens X)).inv ≫ liftedOpenCorepresentable U

/-- On every chain of opens the corepresentable is the coherent simplex
of the original covariant Hom maps, regarded as maps of discrete spaces. -/
theorem openCorepresentable_app {X : Type u} [TopologicalSpace X] (U : Opens X)
    (d : SimplexCategoryᵒᵖ) (s : (opensNerve X).obj d) :
    (openCorepresentable U).app d s =
      ordinaryChainSimplex (s ⋙ AsSmall.down ⋙ coyoneda.obj (op U) ⋙ discreteKanFunctor) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftCone_comp_openCorepresentable {I X : Type u} [SmallCategory I] [TopologicalSpace X]
    {F : I ⥤ Opens X} (c : Cocone F) (U : Opens X) :
    liftCone (nerveCoconeDiagram c) ≫ liftedOpenCorepresentable U =
      strictKanCoconeNerve ((openHomDiagram U).mapCocone c)
        (fun V ↦ (discreteKan (U ⟶ F.obj V)).property) (discreteKan (U ⟶ c.pt)).property := by
  let G : OrdinaryRightCone I ⥤ Opens X :=
    CategoryTheory.Join.mkFunctor F ((Functor.const _).obj c.pt)
      { app := fun a ↦ c.ι.app a.1
        naturality := by
          rintro ⟨a, t⟩ ⟨b, s⟩ ⟨f, g⟩
          exact c.w f }
  have hG : OrdinaryRightCone.incl I ⋙ G = F := rfl
  have he := nerveCoconeDiagram_eq c G hG rfl
  rw [← he, liftCone, Functor.map_comp, Category.assoc, Category.assoc, liftedOpenCorepresentable,
    strictKanDiagramNerve_restrict]
  have hg : G ⋙ openHomDiagram U = coconeExtendToRightCone ((openHomDiagram U).mapCocone c) := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
    · cases a <;> rfl
    · cases a <;> cases b
      case right.left => cases f
      all_goals
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro x
        exact Subsingleton.elim (α := U ⟶ G.obj _) _ _
  have hc {A B : OrdinaryRightCone I ⥤ SSet.{u}} (h : A = B)
      (hA : ∀ a, (A.obj a).KanComplex) (hB : ∀ a, (B.obj a).KanComplex) :
      strictKanDiagramNerve A hA = strictKanDiagramNerve B hB := by
    subst B
    rfl
  unfold strictKanCoconeNerve
  erw [hc hg]
  rfl

/-- The raised ordinary cocone, postcomposed with the actual corepresentable,
is the Book's strict Kan cocone on the original postcomposition maps. -/
theorem openCorepresentable_nerveCocone {I X : Type u} [SmallCategory I] [TopologicalSpace X]
    {F : I ⥤ Opens X} (c : Cocone F) (U : Opens X) :
    simplicialRightConeFunctor.map (nerveAsSmallIso.{u, u, u + 1} I).hom ≫
        (nerveCoconeDiagram (raisedOrdinaryCocone c) ≫ openCorepresentable U) =
      strictKanCoconeNerve ((openHomDiagram U).mapCocone c)
        (fun V ↦ (discreteKan (U ⟶ F.obj V)).property) (discreteKan (U ⟶ c.pt)).property := by
  erw [← Category.assoc, ← liftCone_nerveCoconeDiagram, Category.assoc, openCorepresentable,
    Iso.hom_inv_id_assoc, liftCone_comp_openCorepresentable]

private def constComponentsEquiv (A : Type u) :
    SSet.π₀ ((SimplicialObject.const (Type u)).obj A) ≃ A where
  toFun := SSet.π₀.lift (X := (SimplicialObject.const (Type u)).obj A)
    (fun a ↦ a) (fun {_ _} e ↦ e.src_eq.symm.trans e.tgt_eq)
  invFun := fun a ↦ SSet.π₀.mk a
  left_inv := by
    intro x
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  right_inv := fun _ ↦ rfl

private theorem isIso_of_geometric_const_map {A B : Type u} (f : A ⟶ B)
    (h : simplicialGeometricWeakEquivalences ((SimplicialObject.const (Type u)).map f)) : IsIso f := by
  let g := (SimplicialObject.const (Type u)).map f
  have h' := (CategoryTheory.isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components g h)
  have he : (f : A → B) = constComponentsEquiv B ∘ (SSet.π₀Functor.map g) ∘
      (constComponentsEquiv A).symm := by
    funext a
    rfl
  exact (CategoryTheory.isIso_iff_bijective f).2
    (he ▸ (constComponentsEquiv B).bijective.comp (h'.comp (constComponentsEquiv A).symm.bijective))

private theorem isColimitDiagram_strictConstCocone_iff {I : Type u} [SmallCategory I]
    [CategoryTheory.IsFiltered I] {F : I ⥤ Type u} (c : Cocone F) :
    IsColimitDiagram (strictKanCoconeNerve ((SimplicialObject.const (Type u)).mapCocone c)
        (fun i ↦ (discreteKan (F.obj i)).property) (discreteKan c.pt).property) ↔
      Nonempty (IsColimit c) := by
  let T := SimplicialObject.const (Type u)
  let b := T.mapCocone c
  let hc := isColimitOfPreserves T (colimit.isColimit F)
  let e := (colimit.isColimit (F ⋙ T)).coconePointUniqueUpToIso hc
  have he : e.hom ≫ T.map (colimit.desc F c) = colimit.desc (F ⋙ T) b := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc, ← Category.assoc]
    have hh : colimit.ι (F ⋙ T) i ≫ e.hom = T.map (colimit.ι F i) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit (F ⋙ T)) hc i
    rw [hh, ← Functor.map_comp, colimit.ι_desc]
    rfl
  rw [isColimitDiagram_strictKanCoconeNerve_iff_geometric, ← he,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  constructor
  · intro h
    exact ((colimit.isColimit F).nonempty_isColimit_iff_isIso_desc).2
      (isIso_of_geometric_const_map _ h)
  · rintro ⟨h⟩
    let : IsIso (colimit.desc F c) :=
      ((colimit.isColimit F).nonempty_isColimit_iff_isIso_desc).1 ⟨h⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _


set_option maxHeartbeats 800000 in
/-- On every small filtered ordinary cocone, preservation by the Book
corepresentable is exactly the ordinary Hom colimit test, on the same legs. -/
theorem isColimitDiagram_openCorepresentable_nerve_iff
    {I X : Type u} [SmallCategory I] [CategoryTheory.IsFiltered I] [TopologicalSpace X]
    {F : I ⥤ Opens X} (c : Cocone F) (U : Opens X) :
    IsColimitDiagram (nerveCoconeDiagram (raisedOrdinaryCocone c) ≫ openCorepresentable U) ↔
      Nonempty (IsColimit ((coyoneda.obj (op U)).mapCocone c)) := by
  have h := (isCofinal_of_isIso (nerveLift I).hom).isColimitDiagram_reindex_iff
    (nerveCoconeDiagram (raisedOrdinaryCocone c) ≫ openCorepresentable U)
  have he := congrArg (IsColimitDiagram (K := L.obj (nerve I))) (openCorepresentable_nerveCocone c U)
  let b := (coyoneda.obj (op U)).mapCocone c
  have hb := isColimitDiagram_strictConstCocone_iff b
  exact h.symm.trans (he.to_iff.trans hb)

/-- Raising an ordinary cocone preserves and reflects its colimit property in the nerve. -/
theorem isColimitDiagram_raisedOrdinaryCocone_iff {I D : Type u}
    [SmallCategory I] [SmallCategory D] {F : I ⥤ D} (c : Cocone F) :
    IsColimitDiagram (nerveCoconeDiagram (raisedOrdinaryCocone c)) ↔ Nonempty (IsColimit c) :=
  (isColimitDiagram_nerveCoconeDiagram_iff (raisedOrdinaryCocone c)).trans
    (raisedOrdinaryCocone_isColimit_iff c)

private theorem cone_eq_of_base_apex_label {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    {K : SSet.{u}} {p q : simplicialRightCone K ⟶ nerve D}
    (h : simplicialRightConeDiagram.app K ≫ p = simplicialRightConeDiagram.app K ≫ q)
    (h' : label p (simplicialRightConeVertex K) = label q (simplicialRightConeVertex K)) :
    p = q := by
  apply cone_eq_of_base_apex h
  apply nerveMap_eq_of_labels
  intro x
  have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
    SSet.stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  subst x
  exact h'

private theorem reindexed_imageCocone_base {D : Type u} [PartialOrder D] {K : SSet.{u + 1}}
    (p : K ⟶ nerve (adjoinUniverse D)) (c : Cocone (imageInclusion p)) :
    simplicialRightConeDiagram.app K ≫
      (simplicialRightConeFunctor.map (mapToImage p) ≫ nerveCoconeDiagram (raisedOrdinaryCocone c)) = p := by
  erw [← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Category.assoc, nerveCoconeDiagram_base]
  exact mapToImage_comp p

private def imageCocone {D : Type u} [PartialOrder D] {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ nerve (adjoinUniverse D)) :
    Cocone (imageInclusion (simplicialRightConeDiagram.app K ≫ q)) where
  pt := AsSmall.down.obj (label q (simplicialRightConeVertex K))
  ι :=
    { app := fun a ↦ by
        have ha := (mapToImage_surjective (simplicialRightConeDiagram.app K ≫ q)) (AsSmall.up.obj a)
        let x := Classical.choose ha
        have hx := Classical.choose_spec ha
        have h : label (simplicialRightConeDiagram.app K ≫ q) x = AsSmall.up.obj a.val := by
          exact (congrArg (fun g ↦ label g x) (mapToImage_comp _)).symm.trans
            (congrArg (asSmallLift (imageInclusion (simplicialRightConeDiagram.app K ≫ q))).obj hx)
        exact AsSmall.down.map (eqToHom h.symm ≫ coneHom q x)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem imageCocone_reindex {D : Type u} [PartialOrder D] {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ nerve (adjoinUniverse D)) :
    simplicialRightConeFunctor.map (mapToImage (simplicialRightConeDiagram.app K ≫ q)) ≫
      nerveCoconeDiagram (raisedOrdinaryCocone (imageCocone q)) = q := by
  let := thin_asSmall D
  apply cone_eq_of_base_apex_label
  · exact reindexed_imageCocone_base _ _
  · change label (nerveCoconeDiagram (raisedOrdinaryCocone (imageCocone q)))
      ((simplicialRightConeFunctor.map _).app (op ⦋0⦌) (simplicialRightConeVertex K)) = _
    erw [simplicialRightConeVertex_map, nerveCoconeDiagram_apex]
    rfl

/-- The nerve of the opens admits filtered colimits in the ambient universe
of spaces. The colimit is computed by the union of the opens in the diagram. -/
theorem hasKappaFilteredColimits_opensNerve (X : Type u) [TopologicalSpace X] :
    HasKappaFilteredColimits (opensNerve X) Cardinal.aleph0.{u + 1} where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit hK p := by
    let c := CompleteLattice.colimitCocone (imageInclusion p)
    let q := nerveCoconeDiagram (raisedOrdinaryCocone c.cocone)
    refine ⟨simplicialRightConeFunctor.map (mapToImage p) ≫ q, reindexed_imageCocone_base _ _, ?_⟩
    exact ((mapToImage_cofinal p hK).isColimitDiagram_reindex_iff q).2
      ((isColimitDiagram_raisedOrdinaryCocone_iff _).2 ⟨c.isColimit⟩)

private theorem isFiltered_nerve_of_directed (I : Type u) [PartialOrder I] [IsDirectedOrder I]
    [Nonempty I] : IsFiltered (nerve I) := by
  apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
  intro A hA
  let := (hasCardinalLT_aleph0_iff (↥A)).1 hA
  exact A.toFinite.bddAbove

/-- Filtered ordinary posets remain filtered in the larger simplicial
universe used by the corepresentable. -/
theorem isFiltered_raisedPosetNerve (I : Type u) [PartialOrder I] [IsDirectedOrder I] [Nonempty I] :
    IsFiltered (nerve (AsSmall.{u + 1} I)) := by
  apply (isKappaFiltered_iff_of_iso (nerveLift I) _).1
  apply (isKappaFiltered_iff_shared _ _).2
  apply (LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
  have h := isFiltered_nerve_of_directed I
  exact (isKappaFiltered_iff_shared _ _).1
    (by
      have hl := (isKappaFiltered_lift_iff.{u, u, u + 1} (nerve I) Cardinal.aleph0.{u}).2 h
      simpa only [Cardinal.lift_aleph0] using hl)

/-- HTT Example 5.3.4.3. The actual space-valued covariant Hom preserves
colimits of all filtered ∞-category shapes precisely for compact opens. -/
theorem isKappaContinuous_openCorepresentable_aleph0_iff_isCompact
    {X : Type u} [TopologicalSpace X] (U : Opens X) :
    IsKappaContinuous (openCorepresentable U) Cardinal.aleph0.{u + 1} ↔ IsCompact (U : Set X) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  constructor
  · intro h
    apply (isCardinalPresentable_aleph0_opens_iff_isCompact U).1
    apply (isCardinalPresentable_aleph0_iff_isCompactElement U).2
    rw [isCompactElement_iff_le_of_directed_sSup_le]
    intro A hn hd hU
    let : Nonempty A := hn.to_subtype
    let : IsDirectedOrder A := ⟨fun a b ↦ by
      obtain ⟨z, hz, ha, hb⟩ := hd a a.property b b.property
      exact ⟨⟨z, hz⟩, ha, hb⟩⟩
    let F : A ⥤ Opens X := (show Monotone (Subtype.val : A → Opens X) from fun _ _ h ↦ h).functor
    let c := CompleteLattice.colimitCocone F
    have hc := (isColimitDiagram_raisedOrdinaryCocone_iff c.cocone).2 ⟨c.isColimit⟩
    have ht := h.preserves_colimit (isFiltered_raisedPosetNerve A) _ hc
    obtain ⟨ht⟩ := (isColimitDiagram_openCorepresentable_nerve_iff c.cocone U).1 ht
    have hhom : U ⟶ c.cocone.pt := homOfLE (by
      change U ≤ ⨆ a : A, (a : Opens X)
      simpa only [sSup_eq_iSup'] using hU)
    obtain ⟨a, f, -⟩ := Types.jointly_surjective_of_isColimit ht hhom
    exact ⟨a, a.property, leOfHom f⟩
  · intro h
    let : IsCardinalPresentable U Cardinal.aleph0.{u} :=
      (isCardinalPresentable_aleph0_opens_iff_isCompact U).2 h
    refine ⟨hasKappaFilteredColimits_opensNerve X, inferInstance, ?_⟩
    intro K hK q hq
    let p := simplicialRightConeDiagram.app K ≫ q
    let c := imageCocone q
    let i := mapToImage p
    have hi : IsCofinal i := mapToImage_cofinal p hK
    have he : simplicialRightConeFunctor.map i ≫ nerveCoconeDiagram (raisedOrdinaryCocone c) = q :=
      imageCocone_reindex q
    have hqc : IsColimitDiagram (nerveCoconeDiagram (raisedOrdinaryCocone c)) :=
      (hi.isColimitDiagram_reindex_iff _).1 ((congrArg (IsColimitDiagram (K := K)) he).mpr hq)
    obtain ⟨hc⟩ := (isColimitDiagram_raisedOrdinaryCocone_iff c).1 hqc
    let := imageIndex_filtered p hK
    let : IsCardinalFiltered (imageIndex p) Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff _).2 inferInstance
    let := preservesColimitsOfShape_of_isCardinalPresentable (X := U) Cardinal.aleph0.{u} (imageIndex p)
    have hp := (isColimitDiagram_openCorepresentable_nerve_iff c U).2
      ⟨isColimitOfPreserves _ hc⟩
    have ht := (hi.isColimitDiagram_reindex_iff
      (nerveCoconeDiagram (raisedOrdinaryCocone c) ≫ openCorepresentable U)).2 hp
    erw [← Category.assoc, he] at ht
    exact ht


/-- The open at a vertex of an actual diagram of opens. -/
def diagramOpen {X : Type u} [TopologicalSpace X] {K : SSet.{u + 1}}
    (p : K ⟶ opensNerve X) (x : K _⦋0⦌) : Opens X :=
  AsSmall.down.obj (nerveEquiv (p.app (op ⦋0⦌) x))

/-- The open at the apex of an actual cocone of opens. -/
abbrev coconeOpen {X : Type u} [TopologicalSpace X] {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ opensNerve X) : Opens X :=
  diagramOpen q (simplicialRightConeVertex K)

/-- The inclusion from a vertex to the apex, read from the actual cocone edge. -/
@[no_expose] def openCoconeLeg {X : Type u} [TopologicalSpace X] {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ opensNerve X) (x : K _⦋0⦌) :
    diagramOpen (simplicialRightConeDiagram.app K ≫ q) x ⟶ coconeOpen q :=
  AsSmall.down.map (coneHom q x)

private theorem isColimit_openHomCocone_iff {I X : Type u} [SmallCategory I]
    [CategoryTheory.IsFiltered I] [TopologicalSpace X] {F : I ⥤ Opens X}
    (c : Cocone F) (U : Opens X) :
    Nonempty (IsColimit ((coyoneda.obj (op U)).mapCocone c)) ↔
      (Nonempty (U ⟶ c.pt) → ∃ j, Nonempty (U ⟶ F.obj j)) := by
  constructor
  · rintro ⟨h⟩ ⟨f⟩
    obtain ⟨j, g, -⟩ := Types.jointly_surjective_of_isColimit h f
    exact ⟨j, ⟨g⟩⟩
  · intro h
    refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f ↦ ?_) (fun j f g _ ↦ ?_)⟩
    · obtain ⟨j, ⟨g⟩⟩ := h ⟨f⟩
      exact ⟨j, g, Subsingleton.elim (α := U ⟶ c.pt) _ _⟩
    · exact ⟨j, 𝟙 j, Subsingleton.elim (α := U ⟶ F.obj j) _ _⟩

/-- For any filtered simplicial shape, the actual cocone of corepresented
spaces is colimiting exactly when every inclusion into its apex factors
through one of its original legs. -/
theorem isColimitDiagram_openCorepresentable_iff_factors
    {X : Type u} [TopologicalSpace X] {K : SSet.{u + 1}}
    (hK : IsFiltered K) (q : simplicialRightCone K ⟶ opensNerve X) (U : Opens X) :
    IsColimitDiagram (q ≫ openCorepresentable U) ↔
      ∀ g : U ⟶ coconeOpen q, ∃ (x : K _⦋0⦌)
        (f : U ⟶ diagramOpen (simplicialRightConeDiagram.app K ≫ q) x), f ≫ openCoconeLeg q x = g := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let c := imageCocone q
  let i := mapToImage p
  let := imageIndex_filtered p hK
  have hi : IsCofinal i := mapToImage_cofinal p hK
  have he := imageCocone_reindex q
  let b := nerveCoconeDiagram (raisedOrdinaryCocone c)
  have ht := hi.isColimitDiagram_reindex_iff (b ≫ openCorepresentable U)
  have hw : simplicialRightConeFunctor.map i ≫ (b ≫ openCorepresentable U) =
      q ≫ openCorepresentable U :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ openCorepresentable U) he)
  refine (congrArg (IsColimitDiagram (K := K)) hw).to_iff.symm.trans
    (ht.trans ((isColimitDiagram_openCorepresentable_nerve_iff c U).trans
      ((isColimit_openHomCocone_iff c U).trans ?_)))
  constructor
  · intro h g
    obtain ⟨⟨_, x, rfl⟩, ⟨f⟩⟩ := h ⟨g⟩
    exact ⟨x, f, Subsingleton.elim _ _⟩
  · rintro h ⟨g⟩
    obtain ⟨x, f, -⟩ := h g
    exact ⟨⟨_, x, rfl⟩, ⟨f⟩⟩

section Corepresentation

open MorphismProperty SSet
open LeanFormalizations.Quasicategories (leftFibrations rightFibrations
  leftFibrations_iff_op_rightFibrations rightFibrations_ulift uliftStdIso vertexFiberMap)

variable {X : Type u} [TopologicalSpace X]

private abbrev oppositeOpenHom (U : Opens X) := openHomDiagram U ⋙ SSet.opFunctor

private theorem mono_relativeOpenProjection (U : Opens X) :
    Mono (relativeNerveProjection (oppositeOpenHom U)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.mono_iff_injective _).2
  rintro ⟨a, f, hf⟩ ⟨b, g, hg⟩ e
  change a = b at e
  subst b
  congr
  funext j
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := U ⟶ a.obj j) _ _

private theorem relativeOpenProjection_range (U : Opens X) :
    SSet.Subcomplex.range (relativeNerveProjection (oppositeOpenHom U)) =
      SSet.Subcomplex.range (underProjection U) := by
  ext ⟨⟨n⟩⟩ s
  rw [show s ∈ (SSet.Subcomplex.range (underProjection U)).obj (op ⦋n⦌) ↔
    Nonempty (U ⟶ s.obj 0) from underProjection_app_range U s]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.value 0).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))⟩
  · rintro ⟨f⟩
    let value (j : Fin (n + 1)) : (Δ[j.val] : SSet.{u}) ⟶ (oppositeOpenHom U).obj (s.obj j) :=
      { app := fun _ ↦ ↾fun _ ↦ f ≫ s.map (homOfLE (Fin.zero_le j))
        naturality := fun _ _ _ ↦ rfl }
    refine ⟨⟨s, value, ?_⟩, rfl⟩
    intro i j h
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim (α := U ⟶ s.obj j) _ _

private def underOpenIsoRelative (U : Opens X) :
    simplicialUndercategory (SSet.const (nerveVertex U) : (Δ[0] : SSet.{u}) ⟶ nerve (Opens X)) ≅
      relativeNerve (oppositeOpenHom U) := by
  letI := mono_relativeOpenProjection U
  letI := mono_underProjection U
  exact asIso (SSet.Subcomplex.toRange (underProjection U)) ≪≫
    eqToIso (congrArg SSet.Subcomplex.toSSet (relativeOpenProjection_range U).symm) ≪≫
    (asIso (SSet.Subcomplex.toRange (relativeNerveProjection (oppositeOpenHom U)))).symm

private theorem subcomplex_eqToIso_inclusion {K : SSet.{u}} {A B : K.Subcomplex} (h : A = B) :
    (eqToIso (congrArg SSet.Subcomplex.toSSet h)).hom ≫ B.ι = A.ι := by
  subst B
  exact Category.id_comp _

private theorem underOpenIsoRelative_projection (U : Opens X) :
    (underOpenIsoRelative U).hom ≫ relativeNerveProjection (oppositeOpenHom U) =
      underProjection U := by
  let := mono_relativeOpenProjection U
  let := mono_underProjection U
  unfold underOpenIsoRelative
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  have h := SSet.Subcomplex.toRange_ι (relativeNerveProjection (oppositeOpenHom U))
  have hh : inv (SSet.Subcomplex.toRange (relativeNerveProjection (oppositeOpenHom U))) ≫
      relativeNerveProjection (oppositeOpenHom U) =
      (SSet.Subcomplex.range (relativeNerveProjection (oppositeOpenHom U))).ι :=
    (IsIso.inv_comp_eq _).2 h.symm
  rw [hh]
  trans SSet.Subcomplex.toRange (underProjection U) ≫ (SSet.Subcomplex.range (underProjection U)).ι
  · rw [subcomplex_eqToIso_inclusion (relativeOpenProjection_range U).symm]
  · exact SSet.Subcomplex.toRange_ι _

/-- The value of the strict diagram of an open is the literal Book right
mapping space, using the mounted identification with the ordinary Hom. -/
def openHomDiagramRightMappingIso (U V : Opens X) :
    ordinaryNerveRightMappingSpace U V ≅ (openHomDiagram U).obj V :=
  ordinaryNerveRightMappingIso U V ≪≫
    (Functor.const SimplexCategoryᵒᵖ).mapIso (Equiv.ulift.toIso)

/-- In degree zero the comparison uses the original inclusion edge. -/
theorem openHomDiagramRightMappingIso_inv_vertex (U V : Opens X) (f : U ⟶ V) :
    (openHomDiagramRightMappingIso U V).inv.app (op ⦋0⦌) f =
      (ordinaryNerveRightMappingVertexEquiv U V).symm f :=
  ordinaryNerveRightMappingIso_inv_app_zero U V f


/-- The literal fiber of the undercategory at `V` is the right mapping
space from `U` to `V`. Both identifications use the ordinary inclusion. -/
@[no_expose] def openUnderFiberIso (U V : Opens X) :
    ordinaryNerveRightMappingSpace U V ≅
      pullback (simplicialUndercategoryProjection (SSet.const (nerveVertex U) :
        (Δ[0] : SSet.{u}) ⟶ nerve (Opens X))) (SSet.const (nerveVertex V) : (Δ[0] : SSet.{u}) ⟶ nerve (Opens X)) := by
  let e := underOpenIsoRelative U
  have h : relativeNerveProjection (oppositeOpenHom U) = e.inv ≫ underProjection U := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc]
    exact underOpenIsoRelative_projection U
  let hp : IsPullback (relativeNerveFiberInclusion (oppositeOpenHom U) V ≫ e.inv)
      (SSet.stdSimplex.isTerminalObj₀.from ((oppositeOpenHom U).obj V))
      (underProjection U) (SSet.const (nerveVertex V)) :=
    (isPullback_relativeNerveFiber (oppositeOpenHom U) V).of_iso
      (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom] using h)
      (by simp only [Iso.refl_hom, Category.comp_id]; rfl)
  exact openHomDiagramRightMappingIso U V ≪≫ hp.isoPullback

private abbrev liftOpposite := L ⋙ SSet.opFunctor.{u + 1}

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_liftOpposite_vertexFiberMap {B : SSet.{u + 1}} {S₀ : SSet.{u}}
    {P Q : Over S₀} (f : P ⟶ Q) (hf : RightFibrationPointwiseEquivalence f)
    (e : liftOpposite.obj S₀ ≅ B) (v : (Δ[0] : SSet.{u + 1}) ⟶ B) :
    simplicialGeometricWeakEquivalences
      (vertexFiberMap (liftOpposite.map P.hom ≫ e.hom) (liftOpposite.map Q.hom ≫ e.hom)
        (liftOpposite.map f.left) (by rw [← Category.assoc, ← Functor.map_comp, Over.w]) v) := by
  let T := liftOpposite
  let ff : T.FullyFaithful := fullyFaithfulSSetULift.comp SSet.opEquivalence.fullyFaithfulFunctor
  let holdLimits : PreservesLimitsOfShape WalkingCospan (L : SSet.{u} ⥤ SSet.{u + 1}) := by
    unfold L SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let : PreservesLimits SSet.opFunctor.{u + 1} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let d : T.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u + 1}) :=
    SSet.opFunctor.mapIso (uliftStdIso.{u, u + 1} ⦋0⦌) ≪≫ SSet.stdSimplex.opIso ⦋0⦌
  let v₀ := ff.preimage (d.hom ≫ v ≫ e.inv)
  have hv : T.map v₀ ≫ e.hom = d.hom ≫ v := by
    change T.map (ff.preimage (d.hom ≫ v ≫ e.inv)) ≫ e.hom = _
    rw [ff.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let h (R : Over S₀) :
      IsPullback (T.map (pullback.fst R.hom v₀)) (T.map (pullback.snd R.hom v₀) ≫ d.hom)
        (T.map R.hom ≫ e.hom) v := by
    let pl : PreservesLimit (cospan R.hom v₀) L := holdLimits.preservesLimit (K := cospan R.hom v₀)
    exact (((IsPullback.of_hasPullback R.hom v₀).map L).map SSet.opFunctor.{u + 1}).of_iso
      (Iso.refl _) (Iso.refl _) d e
      (by rfl)
      (by rfl)
      (by rfl) hv
  let g := vertexFiberMap P.hom Q.hom f.left f.w v₀
  let g' := vertexFiberMap (T.map P.hom ≫ e.hom) (T.map Q.hom ≫ e.hom)
    (T.map f.left) (by rw [← Category.assoc, ← Functor.map_comp, Over.w]) v
  have hs : T.map g ≫ (h Q).isoPullback.hom = (h P).isoPullback.hom ≫ g' := by
    apply pullback.hom_ext
    · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, g', vertexFiberMap, pullback.lift_fst]
      rw [← Functor.map_comp, show g ≫ pullback.fst Q.hom v₀ =
        pullback.fst P.hom v₀ ≫ f.left from pullback.lift_fst _ _ _, Functor.map_comp,
        ← Category.assoc, (h P).isoPullback_hom_fst]
    · simp only [Category.assoc, IsPullback.isoPullback_hom_snd, g', vertexFiberMap, pullback.lift_snd]
      rw [← Category.assoc, ← Functor.map_comp, show g ≫ pullback.snd Q.hom v₀ =
        pullback.snd P.hom v₀ from pullback.lift_snd _ _ _]
  change simplicialGeometricWeakEquivalences g'
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (h P).isoPullback.hom,
    ← hs, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hf v₀)))

/-- The original undercategory projection, raised to the universe of spaces. -/
abbrev openUnderLeftFibration (U : Opens X) : Over (opensNerve X) :=
  Over.mk ((SSet.uliftFunctor.{u + 1, u}).map
    (simplicialUndercategoryProjection (SSet.const (nerveVertex U) : Δ[0] ⟶ nerve (Opens X))) ≫
    (nerveAsSmallIso.{u, u, u + 1} (Opens X)).hom)

private abbrev openComparisonBase (X : Type u) [TopologicalSpace X] :
    liftOpposite.obj (nerve (Opens X)).op ≅ opensNerve X :=
  SSet.opFunctorCompOpFunctorIso.app (L.obj (nerve (Opens X))) ≪≫ nerveLift (Opens X)

private abbrev openComparisonTransport (X : Type u) [TopologicalSpace X] :
    Over (nerve (Opens X)).op ⥤ Over (opensNerve X) :=
  Over.post liftOpposite ⋙ Over.map (openComparisonBase X).hom

private def openUnderComparisonSourceIso (U : Opens X) :
    openUnderLeftFibration U ≅ (openComparisonTransport X).obj
      (Over.mk (SSet.opFunctor.map (relativeNerveProjection (oppositeOpenHom U)))) := by
  refine Over.isoMk
    (L.mapIso (underOpenIsoRelative U) ≪≫
      (SSet.opFunctorCompOpFunctorIso.app (L.obj (relativeNerve (oppositeOpenHom U)))).symm) ?_
  change ((L.map (underOpenIsoRelative U).hom) ≫ _) ≫
    (SSet.opFunctor.map (SSet.opFunctor.map (L.map (relativeNerveProjection (oppositeOpenHom U)))) ≫
      (SSet.opFunctorCompOpFunctorIso.app _).hom ≫ _) = _
  simp only [Iso.symm_hom, Category.assoc]
  let j := SSet.opFunctorCompOpFunctorIso.{u + 1}
  let r := L.map (relativeNerveProjection (oppositeOpenHom U))
  have hn : SSet.opFunctor.map (SSet.opFunctor.map r) ≫ (j.app _).hom = (j.app _).hom ≫ r :=
    j.hom.naturality r
  erw [reassoc_of% hn, Category.assoc, Iso.inv_hom_id_assoc]
  change L.map (underOpenIsoRelative U).hom ≫ L.map (relativeNerveProjection (oppositeOpenHom U)) ≫ _ = _
  rw [← Functor.map_comp_assoc, underOpenIsoRelative_projection]
  rfl

private def openUnderComparisonTargetIso (U : Opens X) :
    (openComparisonTransport X).obj (ordinaryOppositeUnstraightening (oppositeOpenHom U)) ≅
      Over.mk (pullback.snd pointedSpacesProjection (openCorepresentable U)) := by
  let f := liftedOpenCorepresentable U
  let e := nerveLift (Opens X)
  let hF := fun V : Opens X ↦ (discreteKan (U ⟶ V)).property
  let t := strictKanDiagramPointedLeftComparison (openHomDiagram U) hF
  letI := isIso_strictKanDiagramPointedLeftComparison (openHomDiagram U) hF
  let h' : IsPullback (pullback.fst pointedSpacesProjection f)
      (pullback.snd pointedSpacesProjection f ≫ e.hom) pointedSpacesProjection (openCorepresentable U) :=
    (IsPullback.of_hasPullback pointedSpacesProjection f).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [openCorepresentable, e, f])
  refine Over.isoMk (asIso t ≪≫ h'.isoPullback) ?_
  change (t ≫ h'.isoPullback.hom) ≫ pullback.snd pointedSpacesProjection (openCorepresentable U) = _
  erw [Category.assoc, h'.isoPullback_hom_snd, ← Category.assoc,
    strictKanDiagramPointedLeftComparison_projection]
  rfl

/-- The comparison of the original corepresentable left fibration with the
classifier pullback is a single map over the entire nerve of opens. -/
@[no_expose] def openCorepresentableComparison (U : Opens X) :
    openUnderLeftFibration U ⟶ Over.mk (pullback.snd pointedSpacesProjection (openCorepresentable U)) :=
  (openUnderComparisonSourceIso U).hom ≫
    (openComparisonTransport X).map (relativeNerveToCoherentUnstraightening (oppositeOpenHom U)) ≫
    (openUnderComparisonTargetIso U).hom

/-- The comparison represents the original undercategory projection in the
Book's classification of left fibrations. It works over the entire base, so
restriction to any diagram or cocone uses the same comparison. -/
theorem openCorepresentable_classifies (U : Opens X) :
    LeftFibrationCovariantZigzag (openUnderLeftFibration U)
      (Over.mk (pullback.snd pointedSpacesProjection (openCorepresentable U))) := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres (openCorepresentableComparison U)
  · have h := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection
        (SSet.const (nerveVertex U) : (Δ[0] : SSet.{u}) ⟶ nerve (Opens X)))
    have hr := rightFibrations_ulift.{u, u + 1} ((leftFibrations_iff_op_rightFibrations _).1 h)
    have hl : leftFibrations (L.map (underProjection U)) :=
      (leftFibrations_iff_op_rightFibrations _).2 (by
        change rightFibrations (L.map (SSet.opFunctor.map (underProjection U)))
        exact hr)
    exact leftFibrations.comp_mem _ _ hl (MorphismProperty.of_isIso _ _)
  · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  · intro v
    let g := relativeNerveToCoherentUnstraightening (oppositeOpenHom U)
    have hg := relativeNerveToCoherentUnstraightening_pointwise (oppositeOpenHom U)
      (fun V ↦ inferInstanceAs ((discreteKan (U ⟶ V)).obj.op.KanComplex))
    have hw := geometric_liftOpposite_vertexFiberMap g hg (openComparisonBase X) v
    change simplicialGeometricWeakEquivalences
      (((Over.pullback v).map (openCorepresentableComparison U)).left)
    rw [openCorepresentableComparison, Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact hw

end Corepresentation

end
end HigherToposTheory
