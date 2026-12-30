module

public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter5.SliceAdjunction
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory

/-!
# The pullback comparison in slices

The comparison used in HTT Proposition 6.1.5.2 (April 2017, printed pp. 562–565)
is the factorization of the image of the chosen Cartesian family through the
Cartesian family over the image edge. This construction uses the actual arrow
fibers and keeps the two chosen families in its factorization triangle.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open scoped Simplicial

universe u

namespace HigherToposTheory

open IntervalCorrespondence (intervalFace intervalEdge)

set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian family defining reindexing may be chosen with the supplied
Cartesian edge at its prescribed target vertex. -/
theorem IntervalCorrespondence.exists_isAssociatedRight_with_component
    {A B : SSet.{u}} (M : IntervalCorrespondence A B) [IsIso M.source]
    (hp : IsCartesianFibration M.projection)
    (e : (Δ[1] : SSet.{u}) ⟶ M.total) (he : e ≫ M.projection = 𝟙 _)
    (hc : IsCartesianEdge M.projection e) (x : B _⦋0⦌)
    (hx : stdSimplex.δ 0 ≫ e = SSet.const x ≫ M.targetInclusion) :
    ∃ (g : B ⟶ A) (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion),
      (∀ y, IsCartesianEdge M.projection (intervalEdge y ≫ G.hom)) ∧ intervalEdge x ≫ G.hom = e := by
  let ed := snd (Δ[0] : SSet.{u}) Δ[1] ≫ e
  have hed : ed ≫ M.projection = snd (Δ[0] : SSet.{u}) Δ[1] := by
    rw [Category.assoc, he, Category.comp_id]
  have hcart (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
      IsCartesianEdge M.projection (intervalEdge a ≫ ed) := by
    change IsCartesianEdge M.projection (intervalEdge a ≫ snd _ _ ≫ e)
    rw [lift_snd_assoc, Category.id_comp]
    exact hc
  let E := AssociatedRelativeOvercategory.sectionsOfFamily hp ed hed hcart
  let a : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  have hE : E ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 = a ≫ M.target := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
      AssociatedRelativeOvercategory.family_sectionsOfFamily]
    change intervalFace Δ[0] 1 ≫ snd _ _ ≫ e = _
    rw [lift_snd_assoc]
    have hδ : (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        stdSimplex.δ (0 : Fin 2) := by
      change edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 1 = stdSimplex.δ 0
      rw [edgeEndpointPoint_one, Category.comp_id]
    calc
      _ = stdSimplex.δ 0 ≫ e := congrArg (· ≫ e) hδ
      _ = (a ≫ M.target) ≫ pullback.fst _ _ := by rw [hx, Category.assoc]
  let sq : CommSq E a (AssociatedRelativeOvercategory.sectionEvaluation hp 1) M.target := ⟨hE⟩
  let : Mono a := by
    constructor
    intro Z f g _
    exact stdSimplex.isTerminalObj₀.hom_ext f g
  have : HasLiftingProperty a (AssociatedRelativeOvercategory.sectionEvaluation hp 1) :=
    AssociatedRelativeOvercategory.sectionEvaluation_final_rlp hp a (by infer_instance)
  let L := sq.lift
  let g := L ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 ≫ inv M.source
  have h₀ : g ≫ M.source = L ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 := by
    simp only [g, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion :=
    ⟨AssociatedRelativeOvercategory.sectionFamily hp L,
      AssociatedRelativeOvercategory.sectionFamily_over hp L,
      by rw [← AssociatedRelativeOvercategory.sectionEvaluation_fst, ← Category.assoc g, h₀, Category.assoc],
      by rw [← AssociatedRelativeOvercategory.sectionEvaluation_fst, ← Category.assoc, sq.fac_right]⟩
  refine ⟨g, G, AssociatedRelativeOvercategory.sectionFamily_cartesian hp L, ?_⟩
  have hRes : (a ▷ (Δ[1] : SSet.{u})) ≫ G.hom = ed := by
    change (a ▷ (Δ[1] : SSet.{u})) ≫ AssociatedRelativeOvercategory.sectionFamily hp L = _
    rw [← AssociatedRelativeOvercategory.family_precomp, sq.fac_left,
      AssociatedRelativeOvercategory.family_sectionsOfFamily]
  have ha : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫
      (a ▷ (Δ[1] : SSet.{u})) = intervalEdge x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, SSet.comp_const]
  rw [← ha, Category.assoc, hRes]
  exact lift_snd_assoc _ _ _ |>.trans (Category.id_comp _)

/-- Lift a triangle along its given long edge and its given Cartesian last edge. -/
theorem exists_triangle_of_cartesian_last {E B : SSet.{u}} {p : E ⟶ B}
    {e e' : (Δ[1] : SSet.{u}) ⟶ E} (he' : IsCartesianEdge p e')
    (hTarget : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ e')
    (b : (Δ[2] : SSet.{u}) ⟶ B)
    (h₁ : stdSimplex.δ 1 ≫ b = e ≫ p) (h₀ : stdSimplex.δ 0 ≫ b = e' ≫ p) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ 1 ≫ t = e ∧
      stdSimplex.δ 0 ≫ t = e' ∧ t ≫ p = b := by
  let m : (Λ[2, 2] : SSet.{u}) ⟶ E := horn₂₂.isPushout.desc e e' hTarget
  have hι₀₂ : horn₂₂.ι₀₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι = stdSimplex.δ 1 := by simp
  have hι₁₂ : horn₂₂.ι₁₂ ≫ (horn (2 : ℕ) (2 : Fin 3)).ι = stdSimplex.δ 0 := by simp
  have sq : CommSq m (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι p b := by
    refine ⟨horn₂₂.isPushout.hom_ext ?_ ?_⟩
    · change horn₂₂.ι₀₂ ≫ (m ≫ p) = horn₂₂.ι₀₂ ≫ ((horn 2 2).ι ≫ b)
      rw [← Category.assoc, horn₂₂.isPushout.inl_desc, ← Category.assoc, hι₀₂, h₁]
    · change horn₂₂.ι₁₂ ≫ (m ≫ p) = horn₂₂.ι₁₂ ≫ ((horn 2 2).ι ≫ b)
      rw [← Category.assoc, horn₂₂.isPushout.inr_desc, ← Category.assoc, hι₁₂, h₀]
  have hlast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫ m = e' := by
    have h : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 = horn₂₂.ι₁₂ := by
      apply (cancel_mono (horn (2 : ℕ) (2 : Fin 3)).ι).1
      rw [hι₁₂]
      change LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫
        (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι = _
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 0]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    rw [h, horn₂₂.isPushout.inr_desc]
  obtain ⟨⟨l⟩⟩ := (isCartesianEdge_iff_hasLift_lastOuterHorn p e').1 he' 0 sq hlast
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← hι₀₂, Category.assoc]
    change horn₂₂.ι₀₂ ≫ (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι ≫ l.l = _
    rw [l.fac_left, horn₂₂.isPushout.inl_desc]
  · rw [← hι₁₂, Category.assoc]
    change horn₂₂.ι₁₂ ≫ (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι ≫ l.l = _
    rw [l.fac_left, horn₂₂.isPushout.inr_desc]

/-- Factor two edges with the same target and the same image through the Cartesian
one, over the triangle given by repeating the source of the common image. -/
private theorem exists_cartesian_factorization_triangle {E B : SSet.{u}} {p : E ⟶ B}
    {e e' : (Δ[1] : SSet.{u}) ⟶ E} (he' : IsCartesianEdge p e')
    (hTarget : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ e') (hOver : e ≫ p = e' ≫ p) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ 1 ≫ t = e ∧
      stdSimplex.δ 0 ≫ t = e' ∧ t ≫ p = stdSimplex.σ 0 ≫ e' ≫ p := by
  apply exists_triangle_of_cartesian_last he' hTarget
  · rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp, hOver]
  · rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]

private theorem whiskerLeft_endpoint {K : SSet.{u}} (i : Fin 2) :
    K ◁ stdSimplex.δ i =
      fst K (Δ[0] : SSet.{u}) ≫ intervalFace K i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
    have hd : stdSimplex.δ i = (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1]) := by
      fin_cases i
      · change stdSimplex.δ 0 = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 1
        rw [edgeEndpointPoint_one, Category.comp_id]
      · change stdSimplex.δ 1 = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 0
        rw [edgeEndpointPoint_zero, Category.comp_id]
    rw [hd, SSet.comp_const]

private theorem curry_endpoint {K E : SSet.{u}} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ E) (i : Fin 2) :
    uncurry (stdSimplex.δ i ≫ curry H) =
      fst K (Δ[0] : SSet.{u}) ≫ intervalFace K i.rev ≫ H := by
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_endpoint, Category.assoc]

private theorem intervalFace_congr {K E : SSet.{u}} {H H' : K ⊗ (Δ[1] : SSet.{u}) ⟶ E}
    (i : Fin 2) (h : stdSimplex.δ i ≫ curry H = stdSimplex.δ i ≫ curry H') :
    intervalFace K i.rev ≫ H = intervalFace K i.rev ≫ H' := by
  have hc := congrArg uncurry h
  rw [curry_endpoint, curry_endpoint] at hc
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using
    congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) hc

set_option backward.isDefEq.respectTransparency false in
/-- Two families over the same edge, agreeing on their target, give a comparison
in the actual vertex fiber when the second family is Cartesian. Its components
are equivalences precisely where the first family is Cartesian. -/
theorem exists_fiberPullbackComparison {K E B : SSet.{u}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) (f : (Δ[1] : SSet.{u}) ⟶ B)
    (H H' : K ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (hOver : H ≫ p = snd K Δ[1] ≫ f) (hOver' : H' ≫ p = snd K Δ[1] ≫ f)
    (hTarget : intervalFace K 1 ≫ H = intervalFace K 1 ≫ H')
    (hCart' : ∀ x : K _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ H')) :
    ∃ (t : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj E)
      (T : K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p (edgeEndpointPoint f 0)),
      stdSimplex.δ 1 ≫ t = curry H ∧ stdSimplex.δ 0 ≫ t = curry H' ∧
      t ≫ (ihom K).map p = stdSimplex.σ 0 ≫ curry (snd K Δ[1] ≫ f) ∧
      T ≫ pullback.fst p (edgeEndpointPoint f 0) = uncurry (stdSimplex.δ 2 ≫ t) ∧
      (intervalFace K 0 ≫ T) ≫ pullback.fst p (edgeEndpointPoint f 0) = intervalFace K 0 ≫ H ∧
      (intervalFace K 1 ≫ T) ≫ pullback.fst p (edgeEndpointPoint f 0) = intervalFace K 0 ≫ H' ∧
      ∀ x : K _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (intervalEdge x ≫ T)))) ↔ IsCartesianEdge p (intervalEdge x ≫ H) := by
  let q := (ihom K).map p
  have hCart : IsCartesianEdge q (curry H') :=
    (isCartesianEdge_ihom_map_iff hp K _).2 fun x ↦ by
      rw [comp_evalAtVertex, uncurry_curry]
      exact hCart' x
  have hEnd : stdSimplex.δ 0 ≫ curry H = stdSimplex.δ 0 ≫ curry H' := by
    apply uncurry_injective
    rw [curry_endpoint, curry_endpoint]
    exact congrArg (fst K (Δ[0] : SSet.{u}) ≫ ·) hTarget
  have hBase : curry H ≫ q = curry H' ≫ q := by
    dsimp only [q]
    rw [← curry_natural_right, ← curry_natural_right, hOver, hOver']
  obtain ⟨t, ht₁, ht₀, htp⟩ := exists_cartesian_factorization_triangle hCart hEnd hBase
  have htBase : t ≫ q = stdSimplex.σ 0 ≫ curry (snd K Δ[1] ≫ f) := by
    rw [htp, ← curry_natural_right, hOver']
  let d := uncurry (stdSimplex.δ (2 : Fin 3) ≫ t)
  let b := edgeEndpointPoint f 0
  have hd : d ≫ p = stdSimplex.isTerminalObj₀.from (K ⊗ Δ[1]) ≫ b := by
    rw [← uncurry_natural_right, Category.assoc, htBase,
      ← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ 0 =
        stdSimplex.σ 0 ≫ stdSimplex.δ 1 from by decide, Category.assoc,
      uncurry_natural_left, curry_endpoint, show (1 : Fin 2).rev = 0 from by decide]
    simp only [lift_snd_assoc, SSet.const_comp, b, edgeEndpointPoint, SSet.comp_const]
  let T := pullback.lift d (stdSimplex.isTerminalObj₀.from (K ⊗ Δ[1])) hd
  have hT : T ≫ pullback.fst p b = d := pullback.lift_fst _ _ _
  have hFace₀ : stdSimplex.δ 1 ≫ curry d = stdSimplex.δ 1 ≫ curry H := by
    dsimp only [d]
    rw [curry_uncurry, ← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ 2 =
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 from by decide, Category.assoc, ht₁]
  have hFace₁ : stdSimplex.δ 0 ≫ curry d = stdSimplex.δ 1 ≫ curry H' := by
    dsimp only [d]
    rw [curry_uncurry, ← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ 2 =
      stdSimplex.δ 1 ≫ stdSimplex.δ 0 from by decide, Category.assoc, ht₀]
  refine ⟨t, T, ht₁, ht₀, htBase, hT, ?_, ?_, ?_⟩
  · rw [Category.assoc, hT]
    exact intervalFace_congr 1 hFace₀
  · rw [Category.assoc, hT]
    have he := congrArg uncurry hFace₁
    rw [curry_endpoint, curry_endpoint] at he
    simpa only [← Category.assoc, lift_fst, Category.id_comp,
      show (0 : Fin 2).rev = 1 from by decide, show (1 : Fin 2).rev = 0 from by decide] using
      congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) he
  · intro x
    let : InnerFibration p := hp.innerFibration
    let : (pullback p b).Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
    let a := intervalEdge x ≫ T
    let S := t ≫ evalAtVertex x E
    have eval (i : Fin 3) :
        stdSimplex.δ i ≫ S = intervalEdge x ≫ uncurry (stdSimplex.δ i ≫ t) := by
      rw [← Category.assoc, comp_evalAtVertex]
    have hLast : stdSimplex.δ 0 ≫ S = intervalEdge x ≫ H' := by
      rw [eval, ht₀, uncurry_curry]
    have hLong : stdSimplex.δ 1 ≫ S = intervalEdge x ≫ H := by
      rw [eval, ht₁, uncurry_curry]
    have hFirst : stdSimplex.δ 2 ≫ S = a ≫ pullback.fst p b := by
      rw [eval, Category.assoc, hT]
    have hIso := isCartesianEdge_iff_isIso_homMk_of_isTerminal (pullback.snd p b)
      stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv a))
    rw [Edge.mk'_edge, Equiv.symm_apply_apply] at hIso
    rw [← hIso, hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b), ← hFirst, ← hLong]
    exact hp.isCartesianEdge_first_iff_long S (hLast.symm ▸ hCart' x)

@[reassoc]
private theorem arrowPullback_source_fst {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (arrowPullbackCorrespondence f).sourceInclusion ≫ pullback.fst (arrowEndpoint C 1) f =
      pullback.fst (arrowEndpoint C 1) (edgeEndpointPoint f 0) := by
  change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) f 0).inv ≫
    pullback.fst _ _ ≫ pullback.fst (arrowEndpoint C 1) f = _
  rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc]
theorem arrowPullback_target_fst {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (arrowPullbackCorrespondence f).targetInclusion ≫ pullback.fst (arrowEndpoint C 1) f =
      pullback.fst (arrowEndpoint C 1) (edgeEndpointPoint f 1) := by
  change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) f 1).inv ≫
    pullback.fst _ _ ≫ pullback.fst (arrowEndpoint C 1) f = _
  rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing along an edge can compute any supplied pullback of that edge at
the corresponding slice object, with equality of the whole supplied square. -/
theorem exists_arrowPullbackFunctor_with_component {C : SSet.{u}}
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {f : (Δ[1] : SSet.{u}) ⟶ C}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (he : e ≫ arrowEndpoint C 1 = f) (hc : IsCartesianEdge (arrowEndpoint C 1) e) :
    ∃ (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 0))
      (G : (arrowPullbackCorrespondence f).Cylinder
        (g ≫ (arrowPullbackCorrespondence f).sourceInclusion) (arrowPullbackCorrespondence f).targetInclusion)
      (x : (fixedTargetArrowFiber (edgeEndpointPoint f 1)) _⦋0⦌),
      (∀ y, IsCartesianEdge (arrowPullbackCorrespondence f).projection (intervalEdge y ≫ G.hom)) ∧
        intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f = e := by
  let M := arrowPullbackCorrespondence f
  let hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) f) hp
  let e₀ : (Δ[1] : SSet.{u}) ⟶ M.total := pullback.lift e (𝟙 _) (he.trans (Category.id_comp _).symm)
  have he₀ : e₀ ≫ M.projection = 𝟙 _ := pullback.lift_snd _ _ _
  have hc₀ : IsCartesianEdge M.projection e₀ := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) f)
    rwa [show e₀ ≫ pullback.fst (arrowEndpoint C 1) f = e from pullback.lift_fst _ _ _]
  let b : (Δ[0] : SSet.{u}) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 1) :=
    pullback.lift (stdSimplex.δ 0 ≫ e) (𝟙 _) (by rw [Category.assoc, he, Category.id_comp, edgeEndpointPoint_one])
  let x := SSet.yonedaEquiv b
  have hb : SSet.const (X := (Δ[0] : SSet.{u})) x = b := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hx : stdSimplex.δ 0 ≫ e₀ = SSet.const x ≫ M.targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e₀ ≫ pullback.fst (arrowEndpoint C 1) f = e from pullback.lift_fst _ _ _,
        Category.assoc, arrowPullback_target_fst, hb, pullback.lift_fst]
    · have ht : M.targetInclusion ≫ M.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        change (M.target ≫ pullback.fst M.projection _) ≫ M.projection = _
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      change (stdSimplex.δ 0 ≫ e₀) ≫ M.projection = (SSet.const x ≫ M.targetInclusion) ≫ M.projection
      rw [Category.assoc, he₀, Category.comp_id, Category.assoc, ht, SSet.comp_const]
      change stdSimplex.δ 0 = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 1
      rw [edgeEndpointPoint_one, Category.comp_id]
  let : IsIso M.source := inferInstanceAs
    (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) f 0).inv)
  obtain ⟨g, G, hG, hComp⟩ := M.exists_isAssociatedRight_with_component hM e₀ he₀ hc₀ x hx
  refine ⟨g, G, x, hG, ?_⟩
  rw [← Category.assoc, hComp, pullback.lift_fst]

theorem edgeEndpointPoint_map_comp {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (F : C ⟶ D)
    (i : Fin 2) : edgeEndpointPoint (f ≫ F) i = edgeEndpointPoint f i ≫ F := by
  fin_cases i
  · change edgeEndpointPoint (f ≫ F) 0 = edgeEndpointPoint f 0 ≫ F
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero, Category.assoc]
  · change edgeEndpointPoint (f ≫ F) 1 = edgeEndpointPoint f 1 ≫ F
    rw [edgeEndpointPoint_one, edgeEndpointPoint_one, Category.assoc]

/-- Postcomposition on the literal slice, with its target written as the endpoint of
the image edge. -/
noncomputable def arrowEndpointSliceMap {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (F : C ⟶ D) (i : Fin 2) :
    fixedTargetArrowFiber (edgeEndpointPoint f i) ⟶ fixedTargetArrowFiber (edgeEndpointPoint (f ≫ F) i) :=
  SliceAdjunction.arrowSliceMap (edgeEndpointPoint f i) F ≫
    eqToHom (congrArg fixedTargetArrowFiber (edgeEndpointPoint_map_comp f F i).symm)

private theorem fixedTarget_transport_fst {D : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ D} (h : a = b) :
    eqToHom (congrArg fixedTargetArrowFiber h) ≫ pullback.fst (arrowEndpoint D 1) b =
      pullback.fst (arrowEndpoint D 1) a := by
  subst b
  simp

@[reassoc]
theorem arrowEndpointSliceMap_fst {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (F : C ⟶ D) (i : Fin 2) :
    arrowEndpointSliceMap f F i ≫ pullback.fst (arrowEndpoint D 1) (edgeEndpointPoint (f ≫ F) i) =
      pullback.fst (arrowEndpoint C 1) (edgeEndpointPoint f i) ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  rw [arrowEndpointSliceMap, Category.assoc, fixedTarget_transport_fst (edgeEndpointPoint_map_comp f F i).symm]
  exact SliceAdjunction.arrowSliceMap_fst _ _

theorem arrowCoherentSquare_ihom_map {C D : SSet.{u}} (F : C ⟶ D)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{u})).map F) = arrowCoherentSquare e ≫ F := by
  simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison from first pulling back along `f` and then applying `F` to
first applying `F` and then pulling back along `F(f)`. It is induced by factoring the
image of the given Cartesian family through the pullback family in the target. -/
theorem exists_arrowSlicePullbackComparison {C D : SSet.{u}} [D.Quasicategory]
    (hD : IsCartesianFibration (arrowEndpoint D 1))
    (f : (Δ[1] : SSet.{u}) ⟶ C) (F : C ⟶ D)
    {g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 0)}
    {g' : fixedTargetArrowFiber (edgeEndpointPoint (f ≫ F) 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint (f ≫ F) 0)}
    (G : (arrowPullbackCorrespondence f).Cylinder
      (g ≫ (arrowPullbackCorrespondence f).sourceInclusion) (arrowPullbackCorrespondence f).targetInclusion)
    (G' : (arrowPullbackCorrespondence (f ≫ F)).Cylinder
      (g' ≫ (arrowPullbackCorrespondence (f ≫ F)).sourceInclusion)
      (arrowPullbackCorrespondence (f ≫ F)).targetInclusion)
    (hG' : ∀ x, IsCartesianEdge (arrowPullbackCorrespondence (f ≫ F)).projection (intervalEdge x ≫ G'.hom)) :
    ∃ T : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint (f ≫ F) 0),
      intervalFace _ 0 ≫ T = g ≫ arrowEndpointSliceMap f F 0 ∧
      intervalFace _ 1 ≫ T = arrowEndpointSliceMap f F 1 ≫ g' ∧
      ∀ x, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T)))) ↔
        IsLimitDiagram (arrowCoherentSquare (intervalEdge x ≫ G.hom ≫
          pullback.fst (arrowEndpoint C 1) f) ≫ F) := by
  let A := arrowPullbackCorrespondence f
  let B := arrowPullbackCorrespondence (f ≫ F)
  let m := arrowEndpointSliceMap f F 1
  let H := G.hom ≫ pullback.fst (arrowEndpoint C 1) f ≫ (ihom (Δ[1] : SSet.{u})).map F
  let H' := (m ▷ (Δ[1] : SSet.{u})) ≫ G'.hom ≫ pullback.fst (arrowEndpoint D 1) (f ≫ F)
  have hOver : H ≫ arrowEndpoint D 1 = snd _ Δ[1] ≫ f ≫ F := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, arrowEndpoint_postcomp, pullback.condition_assoc]
    change G.hom ≫ A.projection ≫ f ≫ F = _
    rw [← Category.assoc, G.over]
  have hOver' : H' ≫ arrowEndpoint D 1 = snd _ Δ[1] ≫ f ≫ F := by
    dsimp only [H']
    rw [Category.assoc, Category.assoc, pullback.condition]
    change _ ≫ G'.hom ≫ B.projection ≫ f ≫ F = _
    rw [← Category.assoc G'.hom, G'.over, whiskerRight_snd_assoc]
  have hWhisker (i : Fin 2) : intervalFace _ i ≫ (m ▷ (Δ[1] : SSet.{u})) = m ≫ intervalFace _ i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hTarget : intervalFace _ 1 ≫ H = intervalFace _ 1 ≫ H' := by
    dsimp only [H, H']
    rw [reassoc_of% G.atTarget, ← Category.assoc (intervalFace _ 1), hWhisker,
      Category.assoc, reassoc_of% G'.atTarget]
    change A.targetInclusion ≫ pullback.fst (arrowEndpoint C 1) f ≫ (ihom Δ[1]).map F =
      m ≫ B.targetInclusion ≫ pullback.fst (arrowEndpoint D 1) (f ≫ F)
    rw [← Category.assoc A.targetInclusion, arrowPullback_target_fst, arrowPullback_target_fst]
    exact (arrowEndpointSliceMap_fst f F 1).symm
  have hCart' (x : (fixedTargetArrowFiber (edgeEndpointPoint f 1)) _⦋0⦌) :
      IsCartesianEdge (arrowEndpoint D 1) (intervalEdge x ≫ H') := by
    have he : intervalEdge x ≫ (m ▷ (Δ[1] : SSet.{u})) = intervalEdge (m.app _ x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    dsimp only [H']
    rw [← Category.assoc, he, ← Category.assoc]
    exact (hD.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint D 1)
      (f ≫ F)) _).1 (hG' (m.app _ x))
  obtain ⟨_, T, _, _, _, _, h₀, h₁, hT⟩ :=
    exists_fiberPullbackComparison hD (f ≫ F) H H' hOver hOver' hTarget hCart'
  refine ⟨T, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [h₀]
      dsimp only [H]
      rw [reassoc_of% G.atSource]
      change (g ≫ A.sourceInclusion) ≫ pullback.fst (arrowEndpoint C 1) f ≫ (ihom Δ[1]).map F =
        (g ≫ arrowEndpointSliceMap f F 0) ≫ pullback.fst (arrowEndpoint D 1) (edgeEndpointPoint (f ≫ F) 0)
      rw [Category.assoc, ← Category.assoc A.sourceInclusion, arrowPullback_source_fst,
        Category.assoc, arrowEndpointSliceMap_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [h₁]
      dsimp only [H']
      rw [← Category.assoc, hWhisker, Category.assoc, reassoc_of% G'.atSource]
      change m ≫ (g' ≫ B.sourceInclusion) ≫ pullback.fst (arrowEndpoint D 1) (f ≫ F) =
        (m ≫ g') ≫ pullback.fst (arrowEndpoint D 1) (edgeEndpointPoint (f ≫ F) 0)
      rw [Category.assoc g', arrowPullback_source_fst, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro x
    rw [hT x, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    let e := intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f
    have h : intervalEdge x ≫ H = e ≫ (ihom (Δ[1] : SSet.{u})).map F := by
      simp only [H, e, Category.assoc]
    rw [h, arrowCoherentSquare_ihom_map]

end HigherToposTheory
