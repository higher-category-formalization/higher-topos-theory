module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkingDetection
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter2.RelativeCones
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter6.CartesianEdgeColimits
import all HigherToposTheory.Chapter6.MonomorphismImages

/-! # Lifting a Čech resolution to fixed-band gerbes (HTT 7.2.2.26) -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryFirstVertex boundaryLastVertex)
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.CartesianEdgeColimits
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Marks

variable {B : Type (u + 1)} [Category.{u + 1} B] {c : B} {Y : SSet.{u + 1}}
  {d : Y ⟶ nerve B} {f g : Y ⟶ nerve (Over c)}

private def mark (hf : d = f ≫ nerveMap (Over.forget c)) (x : Y _⦋0⦌) :
    nerveEquiv (d.app (op ⦋0⦌) x) ⟶ c :=
  eqToHom (congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app hf (op ⦋0⦌)) x)) ≫ (nerveEquiv (f.app (op ⦋0⦌) x)).hom

private theorem mark_edge (hf : d = f ≫ nerveMap (Over.forget c))
    {x y : Y _⦋0⦌} (a : Edge x y) :
    nerve.homEquiv (a.map d) ≫ mark hf y = mark hf x := by
  subst d
  have h : nerve.homEquiv (a.map (f ≫ nerveMap (Over.forget c))) =
      (Over.forget c).map (nerve.homEquiv (a.map f)) := by
    simp only [nerve.homEquiv, Equiv.coe_fn_mk, CategoryTheory.Functor.map_comp, eqToHom_map]
    rfl
  simp only [mark, eqToHom_refl, h]
  rw [Category.id_comp, Category.id_comp]
  exact Over.w (nerve.homEquiv (a.map f))

private theorem mark_eq_of_vertex (hf : d = f ≫ nerveMap (Over.forget c))
    (hg : d = g ≫ nerveMap (Over.forget c)) (x : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : mark hf x = mark hg x := by
  unfold mark
  have aux (b : B) (p q : Over c) (hp : b = p.left) (hq : b = q.left) (he : p = q) :
      eqToHom hp ≫ p.hom = eqToHom hq ≫ q.hom := by subst q; rfl
  exact aux _ _ _ _ _ (congrArg nerveEquiv h)

private theorem vertex_of_mark_eq (hf : d = f ≫ nerveMap (Over.forget c))
    (hg : d = g ≫ nerveMap (Over.forget c)) (x : Y _⦋0⦌) (h : mark hf x = mark hg x) :
    f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
  have aux (b : B) (p q : Over c) (hp : b = p.left) (hq : b = q.left)
      (he : eqToHom hp ≫ p.hom = eqToHom hq ≫ q.hom) : p = q := by
    have aux (b : B) (a : Over c) (ha : b = a.left) : Over.mk (eqToHom ha ≫ a.hom) = a := by
      subst b
      rw [eqToHom_refl, Category.id_comp]
      rfl
    exact (aux b p hp).symm.trans ((congrArg Over.mk he).trans (aux b q hq))
  exact nerveEquiv.injective (aux _ _ _ _ _ h)

private theorem over_ext (h : f ≫ nerveMap (Over.forget c) = g ≫ nerveMap (Over.forget c))
    (hv : ∀ x, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  have he : f.app (op ⦋n⦌) z ⋙ Over.forget c = g.app (op ⦋n⦌) z ⋙ Over.forget c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) z
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    let a := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
    have hi := (ConcreteCategory.congr_hom (f.naturality a) z).symm.trans
      ((hv _).trans (ConcreteCategory.congr_hom (g.naturality a) z))
    exact congrArg nerveEquiv hi
  · intro i j a
    apply (Over.forget c).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom he a

private theorem vertex_of_target (h : f ≫ nerveMap (Over.forget c) = g ≫ nerveMap (Over.forget c))
    {x y : Y _⦋0⦌} (a : Edge x y) (hy : f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) y) :
    f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
  apply vertex_of_mark_eq rfl h
  rw [← mark_edge (f := f) rfl a, ← mark_edge h a, mark_eq_of_vertex rfl h y hy]

private theorem vertex_of_source (hf : d = f ≫ nerveMap (Over.forget c))
    (hg : d = g ≫ nerveMap (Over.forget c)) {x y : Y _⦋0⦌} (a : Edge x y)
    (ha : Function.Injective (fun k : nerveEquiv (d.app (op ⦋0⦌) y) ⟶ c ↦
      nerve.homEquiv (a.map d) ≫ k))
    (hx : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) :
    f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) y := by
  apply vertex_of_mark_eq hf hg
  apply ha
  exact (mark_edge hf a).trans ((mark_eq_of_vertex hf hg x hx).trans (mark_edge hg a).symm)

end Marks

private abbrev face {K L : SSet.{u + 1}} (y : L _⦋0⦌) :
    simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin K L :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.const y)

private theorem boundary_edge_last (n : ℕ) (x : (∂Δ[n + 2] : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Edge x (boundaryLastVertex (n + 1))) := by
  let i := stdSimplex.obj₀Equiv x.val
  let a := stdSimplex.edge (n + 2) i (Fin.last _) (Fin.le_last _)
  refine ⟨⟨⟨a, ?_⟩, ?_, ?_⟩⟩
  · change a ∈ ∂Δ[n + 2].obj (op ⦋1⦌)
    rw [SSet.boundary_obj_eq_univ 1 (n + 2) (by omega)]
    trivial
  · apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl
  · apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl

private def DetectsMark {B : Type (u + 1)} [Category.{u + 1} B] (c : B)
    {x y : (nerve B) _⦋0⦌} (a : Edge x y) : Prop :=
  Function.Injective (fun k : nerveEquiv y ⟶ c ↦ nerve.homEquiv a ≫ k)

private theorem boundary_ext {B : Type (u + 1)} [Category.{u + 1} B] {c : B}
    {K : SSet.{u + 1}} (k : K _⦋0⦌) (n : ℕ)
    {f g : simplicialJoin K (∂Δ[n + 1] : SSet.{u + 1}) ⟶ nerve (Over c)}
    (h : f ≫ nerveMap (Over.forget c) = g ≫ nerveMap (Over.forget c))
    (hl : face (boundaryLastVertex n) ≫ f = face (boundaryLastVertex n) ≫ g)
    (hd : DetectsMark c ((rightConeEdge k).map
      (face (boundaryFirstVertex n) ≫ f ≫ nerveMap (Over.forget c)))) :
    f = g := by
  have hbase : simplicialJoinInl K _ ≫ f = simplicialJoinInl K _ ≫ g := by
    have e := congrArg (simplicialJoinInl K Δ[0] ≫ ·) hl
    simpa only [face, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] using e
  have hinr (y : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
      (he : face y ≫ f = face y ≫ g) :
      (simplicialJoinInr K _ ≫ f).app (op ⦋0⦌) y =
        (simplicialJoinInr K _ ≫ g).app (op ⦋0⦌) y := by
    have e := congrArg (simplicialJoinInr K Δ[0] ≫ ·) he
    simp only [face, ← Category.assoc, simplicialJoinInr_naturality] at e
    simpa only [Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] using!
      congrArg SSet.yonedaEquiv e
  have hright (y : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
      (simplicialJoinInr K _ ≫ f).app (op ⦋0⦌) y =
        (simplicialJoinInr K _ ≫ g).app (op ⦋0⦌) y := by
    have hlast := hinr _ hl
    cases n with
    | succ n =>
      exact vertex_of_target (by rw [Category.assoc, Category.assoc, h])
        (boundary_edge_last n y).some hlast
    | zero =>
      have hy : y = boundaryFirstVertex 0 ∨ y = boundaryLastVertex 0 := by
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv y.val) with h0 | h1
        · exact Or.inl (Subtype.ext (stdSimplex.obj₀Equiv.injective h0))
        · exact Or.inr (Subtype.ext (stdSimplex.obj₀Equiv.injective h1))
      rcases hy with rfl | rfl
      · let i := face (K := K) (boundaryFirstVertex 0)
        have hs : simplicialJoinInl K Δ[0] ≫ i ≫ f = simplicialJoinInl K Δ[0] ≫ i ≫ g := by
          simp only [i, face, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hbase]
        have ht := vertex_of_source (f := i ≫ f) (g := i ≫ g)
          (Category.assoc _ _ _).symm (by rw [Category.assoc, h]) (rightConeEdge k) hd
          (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) k)
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at ht
        simp only [i, face, ← Category.assoc, simplicialJoinInr_naturality] at ht
        simpa only [Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] using! ht
      · exact hlast
  apply over_ext h
  intro z
  rw [← SSet.yonedaEquiv.apply_symm_apply z, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  rcases simplicialJoin_vertex_cases (SSet.yonedaEquiv.symm z) with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [ha, Category.assoc, Category.assoc, hbase]
  · rw [hb, Category.assoc, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact hright _

/-- Extend the unmarked filler from its last cone, then compare the two markings
on the boundary. For the disconnected boundary of Δ[1], cancellation along
the chosen leg recovers the marking at the first vertex. -/
private theorem colimit_fixed_marks {B : Type (u + 1)} [Category.{u + 1} B] {c : B}
    {K D : SSet.{u + 1}} (χ : D ⟶ nerve B)
    (hp : IsRightFibration (nerveMap (Over.forget c)))
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ pullback χ (nerveMap (Over.forget c)))
    (k : K _⦋0⦌)
    (hu : IsColimitDiagram (q ≫ pullback.fst χ (nerveMap (Over.forget c))))
    (hd : DetectsMark c ((rightConeEdge k).map (q ≫ pullback.fst χ (nerveMap (Over.forget c)) ≫ χ))) :
    IsColimitDiagram q := by
  let p := nerveMap (Over.forget c)
  let U := pullback.fst χ p
  let V := pullback.snd χ p
  have hUV : U ≫ χ = V ≫ p := pullback.condition
  apply (isColimitDiagram_iff_boundaryExtension q).2
  intro n f hf
  obtain ⟨g, hg⟩ := (isColimitDiagram_iff_boundaryExtension _).1 hu n (f ≫ U) (by
    rw [← Category.assoc, hf])
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ ∂Δ[n + 1].ι)
  let i := face (K := K) (boundaryLastVertex n)
  have hi : IsRightAnodyne (i ≫ j) := by
    unfold i face j
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
    exact isRightAnodyne_simplicialJoin_map_id (isRightAnodyne_const_stdSimplex_last _)
  have sq : CommSq (i ≫ f ≫ V) (i ≫ j) p (g ≫ χ) := by
    constructor
    change j ≫ g = f ≫ U at hg
    rw [Category.assoc, Category.assoc, ← hUV, Category.assoc i j, ← Category.assoc j, hg,
      Category.assoc]
  have : sq.HasLift := (hi p hp).sq_hasLift sq
  let l := sq.lift
  have hl : l ≫ p = g ≫ χ := sq.fac_right
  refine ⟨pullback.lift g l hl.symm, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hg
  · rw [Category.assoc, pullback.lift_snd]
    change j ≫ l = f ≫ V
    symm
    apply boundary_ext k n
    · change (f ≫ V) ≫ p = (j ≫ l) ≫ p
      change j ≫ g = f ≫ U at hg
      rw [Category.assoc, Category.assoc, hl, ← hUV, ← Category.assoc j, hg, Category.assoc]
    · exact sq.fac_left.symm.trans (Category.assoc i j l)
    · change DetectsMark c ((rightConeEdge k).map
        (face (boundaryFirstVertex n) ≫ (f ≫ V) ≫ p))
      rw [Category.assoc, ← hUV, ← Category.assoc, show face (boundaryFirstVertex n) ≫ f = q from hf]
      exact hd

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))

private theorem detectsMark_relativeBandFunctor (m : ℕ)
    {x y : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (a : Edge x y)
    (ha : IsEffectiveEpimorphism (a.map (unbandedGerbesTarget X (m + 2)))) :
    DetectsMark (finalBandObject hX ht A) (a.map (relativeBandFunctor hX m)) := by
  let χ := relativeBandFunctor hX m
  have he : (functorOfMapToNerve χ).map (homMk a) = nerve.homEquiv (a.map χ) :=
    SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  change Function.Injective (fun k : (functorOfMapToNerve χ).obj (HomotopyCategory.mk y) ⟶
    finalBandObject hX ht A ↦ nerve.homEquiv (a.map χ) ≫ k)
  rw [← he]
  change Function.Injective (fun k : (functorOfMapToNerve χ).obj (HomotopyCategory.mk y) ⟶
    finalBandObject hX ht A ↦ (functorOfMapToNerve χ).map (homMk a) ≫ k)
  rw [show functorOfMapToNerve χ = _ from functorOfMapToNerve_relativeBandFunctor hX m,
    relativeBandHomotopyFunctor_map]
  intro α β h
  exact marking_eq_of_effectiveEpi (c := finalBandObject hX ht A) ht
    (relativeBandMapOfEdge hX m a) ha (relativeBandToBase_map_relativeBandMapOfEdge hX m a) h

/-- A Čech nerve over an effective epimorphism and the unbanded resolution suffice
for descent of the actual fixed-band gerbe diagram. -/
theorem isSimplicialResolution_bandedGerbes (m : ℕ)
    (W : AugmentedSimplicialObjectIn (bandedGerbes hX ht A m))
    {x y : X _⦋0⦌} {e : Edge x y}
    (hW : IsCechNerveOf (W ≫ bandedGerbesTarget (m + 2)
      (relativeBandFunctor hX m) (fixedBandForget hX ht A)) e)
    (he : IsEffectiveEpimorphism e)
    (hu : IsSimplicialResolution (W ≫ pullback.fst (relativeBandFunctor hX m)
      (nerveMap (fixedBandForget hX ht A)))) :
    IsSimplicialResolution W := by
  let χ := relativeBandFunctor hX m
  let c := finalBandObject hX ht A
  let U := pullback.fst χ (nerveMap (Over.forget c))
  let p := unbandedGerbesTarget X (m + 2)
  let q := augmentedSimplicialObjectConeEquiv _ W
  let k := CechTruncation.degreeVertex.{u + 1} 0
  have hp : IsRightFibration (nerveMap (Over.forget c)) :=
    (fiberedInGroupoids_iff_isRightFibration_nerveMap _).1
      (fiberedInGroupoids_fixedBandForget hX ht A)
  apply colimit_fixed_marks χ hp q k
  · change IsColimitDiagram (q ≫ U)
    rw [show q ≫ U = augmentedSimplicialObjectConeEquiv _ (W ≫ U) by
      simp only [q, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]]
    exact hu
  · apply detectsMark_relativeBandFunctor hX ht A m ((rightConeEdge k).map (q ≫ U))
    obtain ⟨V, hV, hr⟩ := he
    refine ⟨V, ⟨hV.1, hV.2.trans ?_⟩, hr⟩
    rw [← colimitConeLeg_degreeVertex_zero hW]
    have hq : augmentedSimplicialObjectConeEquiv _ (W ≫ bandedGerbesTarget (m + 2) χ
        (fixedBandForget hX ht A)) = (q ≫ U) ≫ p := by
      simp only [q, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
      rfl
    rw [hq]
    rfl

end

end HigherToposTheory.RelativeBandFunctor
