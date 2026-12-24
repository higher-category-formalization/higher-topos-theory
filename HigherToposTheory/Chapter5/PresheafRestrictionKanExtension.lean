module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Left Kan extension via presheaf restriction (HTT Lemma 5.2.6.7)

[HTT Lemma 5.2.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=382),
April 9, 2017, printed p. 364. For any morphism `f : C ⟶ C'` between small
quasicategories and any small-colimit-preserving functor `H : P(C) ⟶ X` into a
quasicategory `X`, the composite
`C' --j_{C'}--> P(C') --G--> P(C) --H--> X`
(where `G = pre(L(f.op))` is restriction along `f`) is a left Kan extension of
`j_C ≫ H` along `f`, witnessed explicitly by whiskering `printedYonedaNaturality f`
with `H`.

Note that once a small-colimit-preserving functor `H : P(C) ⟶ X` is given, the
proof does not require `X` to have all small colimits. Also note the minor typo
in the printed proof on p. 364 (tracked in source erratum #3062), where `j_C ∘ f`
is written in place of `j_{C'} ∘ f`; here the factorization goes through the
corrected target-Yoneda composition `j_{C'} ∘ f`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: The canonical left extension via Yoneda naturality -/

/-- The canonical left extension of `printedYonedaEmbedding C ≫ H` along `ulift.map f`
with target `printedYonedaEmbedding C' ≫ G ≫ H`, formed by whiskering
`printedYonedaNaturality f` with `H`. -/
def presheafRestrictionKanExtension {C C' : SSet.{u}} {X : SSet.{u + 1}}
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X) :
    LeftExtension ((SSet.uliftFunctor.{u + 1, u}).map f) (printedYonedaEmbedding C ≫ H) :=
  let L := SSet.uliftFunctor.{u + 1, u}
  let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
  let ν := printedYonedaNaturality f
  LeftExtension.ofCylinder
    (pushout.desc (ν.h ≫ H) (printedYonedaEmbedding C' ≫ G ≫ H) (by
      rw [← Category.assoc, ν.h₁, Category.assoc, Category.assoc]))
    (by
      rw [LeftExtensionCylinder.sourceIn, Category.assoc, pushout.inl_desc, ← Category.assoc, ν.h₀])

@[simp]
theorem presheafRestrictionKanExtension_target {C C' : SSet.{u}} {X : SSet.{u + 1}}
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X) :
    (presheafRestrictionKanExtension f H).target =
      printedYonedaEmbedding C' ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u} ≫ H := by
  rw [presheafRestrictionKanExtension, LeftExtension.ofCylinder_target, pushout.inr_desc]

@[reassoc (attr := simp)]
theorem prismIn_presheafRestrictionKanExtension_toCylinder {C C' : SSet.{u}} {X : SSet.{u + 1}}
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X) :
    LeftExtensionCylinder.prismIn ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
      (presheafRestrictionKanExtension f H).toCylinder = (printedYonedaNaturality f).h ≫ H := by
  rw [presheafRestrictionKanExtension, LeftExtension.prismIn_toCylinder,
    LeftExtension.ofCylinder_edge, pushout.inl_desc, Equiv.symm_apply_apply, uncurry_curry]

/-! ### Section 2: Lifting Yoneda naturality to a coCartesian cylinder in the correspondence -/

private theorem opEdgeMap_face {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    let σ_op : (Δ[2] : SSet.{u}) ⟶ X.op := (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σ
    stdSimplex.δ (0 : Fin 3) ≫ σ_op =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
    stdSimplex.δ (1 : Fin 3) ≫ σ_op =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (1 : Fin 3) ≫ σ) ∧
    stdSimplex.δ (2 : Fin 3) ≫ σ_op =
      LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  intro σ_op
  have hFace : ∀ (i j : Fin 3), (∀ t : Fin 2,
      (SimplexCategory.δ i).toOrderHom (Fin.rev t) =
        Fin.rev ((SimplexCategory.δ j).toOrderHom t)) →
      stdSimplex.δ i ≫ σ_op =
        LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ j ≫ σ) := by
    intro i j hij
    rw [LeanFormalizations.Quasicategories.opEdgeMap, opFunctor.map_comp]
    dsimp only [σ_op]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply (SSet.opObjEquiv (X := (Δ[2] : SSet.{u}))).injective
    apply stdSimplex.ext
    intro t
    have hL : SSet.opObjEquiv (SSet.yonedaEquiv
        (stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv)) t =
        Fin.rev ((SimplexCategory.δ i).toOrderHom (Fin.rev t)) := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hR : SSet.opObjEquiv (SSet.yonedaEquiv
        ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ j))) t =
        (SimplexCategory.δ j).toOrderHom t := by
      rw [LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
      rfl
    rw [hL, hR, hij t, Fin.rev_rev]
  exact ⟨hFace 0 2 (by decide), hFace 1 1 (by decide), hFace 2 0 (by decide)⟩

private theorem isCocartesianEdge_long_of_first_and_last {X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hf : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hg : IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let : S.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  let σ_op : (Δ[2] : SSet.{u}) ⟶ X.op := (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σ
  obtain ⟨h0, h1, h2⟩ := opEdgeMap_face σ
  have hLast : IsPCartesianEdge (opFunctor.map p) (stdSimplex.δ (0 : Fin 3) ≫ σ_op) := by
    rw [h0]
    exact hf
  have hFirst : IsPCartesianEdge (opFunctor.map p) (stdSimplex.δ (2 : Fin 3) ≫ σ_op) := by
    rw [h2]
    exact hg
  have hLong := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (opFunctor.map p)
    σ_op hLast).1 hFirst
  rwa [h1] at hLong

private def coloredSndIso (K : SSet.{u}) :
    (CartesianIntervalCorrespondence.colored (Over.mk (snd K (Δ[1] : SSet.{u}))) : SSet.{u}) ≅ K where
  hom := (CartesianIntervalCorrespondence.colored (Over.mk (snd K (Δ[1] : SSet.{u})))).ι ≫
    fst K (Δ[1] : SSet.{u})
  inv := Subcomplex.lift SSet.ι₁ (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    change (snd K (Δ[1] : SSet.{u})).app (op ⦋n⦌) (SSet.ι₁.app (op ⦋n⦌) x) ∈
      CartesianIntervalCorrespondence.final.obj (op ⦋n⦌)
    rw [stdSimplex.mem_face_iff]
    intro j
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CartesianMonoidalCategory.lift_snd (𝟙 K)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) (op ⦋n⦌)) x
    change (snd K (Δ[1] : SSet.{u})).app (op ⦋n⦌) (SSet.ι₁.app (op ⦋n⦌) x) = _ at h
    rw [h]
    exact Finset.mem_singleton.2 rfl)
  hom_inv_id := by
    apply (cancel_mono (CartesianIntervalCorrespondence.colored _).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁]
    · simp only [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      ext d ⟨x, hx⟩
      apply stdSimplex.ext
      intro j
      have hmem := (stdSimplex.mem_face_iff _ _).1 hx j
      exact (Finset.mem_singleton.1 hmem).symm
  inv_hom_id := by
    rw [← Category.assoc, Subcomplex.lift_ι]
    simp [SSet.ι₁]

private theorem coloredSndIso_hom_ι₁ (K : SSet.{u}) :
    (coloredSndIso K).hom ≫ SSet.ι₁ =
      (CartesianIntervalCorrespondence.colored (Over.mk (snd K (Δ[1] : SSet.{u})))).ι := by
  have h := (coloredSndIso K).hom_inv_id
  have h' := congrArg (· ≫ (CartesianIntervalCorrespondence.colored
    (Over.mk (snd K (Δ[1] : SSet.{u})))).ι) h
  simpa only [coloredSndIso, Category.assoc, Subcomplex.lift_ι, Category.id_comp] using h'

private def coloredSigma1Iso :
    (CartesianIntervalCorrespondence.colored
      (Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1])) : SSet.{u}) ≅ Δ[1] := by
  let B := Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1])
  have hδ0 : Subcomplex.range (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≤
      CartesianIntervalCorrespondence.colored B := by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    change (stdSimplex.σ (1 : Fin 2)).app (op ⦋n⦌)
      ((stdSimplex.δ (0 : Fin 3)).app (op ⦋n⦌) x) ∈
      CartesianIntervalCorrespondence.final.obj (op ⦋n⦌)
    rw [stdSimplex.mem_face_iff]
    intro j
    change ((SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).toOrderHom (x j)) ∈ _
    have hval : ∀ k : Fin 2,
        (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).toOrderHom k = 1 := by
      decide
    rw [hval]
    exact Finset.mem_singleton.2 rfl
  have hge1 : ∀ (n : ℕ) (x : (Δ[2] : SSet.{u}) _⦋n⦌),
      x ∈ (CartesianIntervalCorrespondence.colored B).obj (op ⦋n⦌) →
      ∀ j : Fin (n + 1), (x j).val ≥ 1 := by
    intro n x hx j
    have h := Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hx j)
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom (x j) = 1 at h
    have hdec : ∀ k : Fin 3, (SimplexCategory.σ (1 : Fin 2)).toOrderHom k = 1 → k.val ≥ 1 := by
      decide
    exact hdec (x j) h
  let toI : (CartesianIntervalCorrespondence.colored B : SSet.{u}) ⟶ Δ[1] :=
    { app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun ⟨x, _⟩ ↦
        let x' : (Δ[2] : SSet.{u}) _⦋n⦌ := x
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦
          ⟨(x' j).val - 1, by
            have hlt : (x' j).val < 3 := (x' j).isLt
            change (x' j).val - 1 < 2
            omega⟩, by
          intro a b hab
          have hmono : (x' a).val ≤ (x' b).val := stdSimplex.monotone_apply x' hab
          show (x' a).val - 1 ≤ (x' b).val - 1
          omega⟩)
      naturality := fun _ _ _ ↦ by
        ext ⟨x, hx⟩
        apply stdSimplex.ext; intro j; rfl }
  refine
    { hom := toI
      inv := Subcomplex.lift (stdSimplex.δ (0 : Fin 3)) hδ0
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (CartesianIntervalCorrespondence.colored B).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    ext ⟨⟨n⟩⟩ ⟨x, hx⟩
    let x' : (Δ[2] : SSet.{u}) _⦋n⦌ := x
    apply stdSimplex.ext
    intro j
    have hge := hge1 n x' hx j
    have hlt : (x' j).val < 3 := (x' j).isLt
    apply Fin.ext
    change (Fin.succ ⟨(x' j).val - 1, by omega⟩).val = (x' j).val
    dsimp [Fin.succ]
    omega
  · ext ⟨⟨n⟩⟩ y j
    change (Fin.succ (y j)).val - 1 = (y j).val
    simp [Fin.succ]

private theorem coloredSigma1Iso_hom_δ0 :
    coloredSigma1Iso.{u}.hom ≫ stdSimplex.δ (0 : Fin 3) =
      (CartesianIntervalCorrespondence.colored
        (Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]))).ι := by
  have h := coloredSigma1Iso.{u}.hom_inv_id
  have h' := congrArg (· ≫ (CartesianIntervalCorrespondence.colored
    (Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]))).ι) h
  simpa only [coloredSigma1Iso, Category.assoc, Subcomplex.lift_ι, Category.id_comp] using h'

private theorem coloredSigma1Iso_inv_ι :
    coloredSigma1Iso.{u}.inv ≫
      (CartesianIntervalCorrespondence.colored
        (Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]))).ι =
      stdSimplex.δ (0 : Fin 3) := by
  rw [← coloredSigma1Iso_hom_δ0, Iso.inv_hom_id_assoc]

private theorem targetInclusion_label {C D : SSet.{u}} (g : D ⟶ C) {K : SSet.{u}} (k : K ⟶ D) :
    let c₁ : K ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let b : Over.mk c₁ ⟶ CartesianIntervalCorrespondence.totalOver g :=
      Over.homMk (k ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion) (by
        change (k ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion) ≫
          (CartesianIntervalCorrespondence.correspondence g).projection = c₁
        rw [Category.assoc, IntervalCorrespondence.targetInclusion, Category.assoc,
          pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
    (CartesianIntervalCorrespondence.probeEquiv g (Over.mk c₁) b).label =
      (CartesianIntervalCorrespondence.colored (Over.mk c₁)).ι ≫ k := by
  intro c₁ b
  have hb : b = CartesianIntervalCorrespondence.constantProbeMap k 1 ≫
      CartesianIntervalCorrespondence.targetOver g := by
    apply Over.OverMorphism.ext; rfl
  rw [hb, CartesianIntervalCorrespondence.probeEquiv_precomp_label,
    CartesianIntervalCorrespondence.probeEquiv_targetOver]
  change CartesianIntervalCorrespondence.coloredMap
      (CartesianIntervalCorrespondence.constantProbeMap k 1) ≫
    (CartesianIntervalCorrespondence.colored
      (CartesianIntervalCorrespondence.constantProbe D 1)).ι ≫ 𝟙 D = _
  rw [CartesianIntervalCorrespondence.coloredMap_ι_assoc]
  change (CartesianIntervalCorrespondence.colored (Over.mk c₁)).ι ≫ k ≫ 𝟙 D = _
  rw [Category.comp_id]

private def pt1Over :
    Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk (stdSimplex.δ (0 : Fin 2)) (by
    change stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 1)
    rw [Category.comp_id, stdSimplex.δ_zero_eq_const])

private theorem isIso_coloredMap_pt1Over :
    IsIso (CartesianIntervalCorrespondence.coloredMap pt1Over.{u}) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (isIso_iff_bijective _).2
  constructor
  · intro u v _
    apply Subtype.ext
    have h := stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm u.val)
      (SSet.yonedaEquiv.symm v.val)
    simpa using congrArg SSet.yonedaEquiv h
  · intro ⟨v, hv⟩
    refine ⟨⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), ?_⟩, ?_⟩
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app d _ ∈
        CartesianIntervalCorrespondence.final.obj d
      rw [stdSimplex.mem_face_iff]; intro k; exact Finset.mem_singleton.2 rfl
    · apply Subtype.ext
      apply stdSimplex.ext; intro k
      have hmem := (stdSimplex.mem_face_iff _ _).1 hv k
      exact (Finset.mem_singleton.1 hmem).symm

private def naturalityCylinder {C C' : SSet.{u}} (f : C ⟶ C') :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    M.Cylinder (printedYonedaEmbedding C ≫ M.sourceInclusion)
      (L.map f ≫ printedYonedaEmbedding C' ≫ M.targetInclusion) := by
  intro L G M
  let ν := printedYonedaNaturality f
  let A : Over (Δ[1] : SSet.{u + 1}) := Over.mk (snd (L.obj C) (Δ[1] : SSet.{u + 1}))
  let pr : CartesianIntervalCorrespondence.Probe G A :=
    ⟨ν.h, (coloredSndIso (L.obj C)).hom ≫ L.map f ≫ printedYonedaEmbedding C', by
      rw [← coloredSndIso_hom_ι₁, Category.assoc, ν.h₁, Category.assoc, Category.assoc]⟩
  let a := (CartesianIntervalCorrespondence.probeEquiv G A).symm pr
  have ha : CartesianIntervalCorrespondence.probeEquiv G A a = pr := Equiv.apply_symm_apply _ _
  refine
    { hom := a.left
      over := Over.w a
      atSource := ?_
      atTarget := ?_ }
  · let c₀ : L.obj C ⟶ (Δ[1] : SSet.{u + 1}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let j₀ : Over.mk c₀ ⟶ A := Over.homMk SSet.ι₀ (by simp [A, c₀, SSet.ι₀])
    let b₀ : Over.mk c₀ ⟶ CartesianIntervalCorrespondence.totalOver G :=
      Over.homMk (printedYonedaEmbedding C ≫ M.sourceInclusion) (by
        change printedYonedaEmbedding C ≫ M.sourceInclusion ≫ M.projection = c₀
        rw [show M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
          by rw [IntervalCorrespondence.sourceInclusion, Category.assoc, pullback.condition,
            SSet.comp_const, SSet.comp_const]]
        exact SSet.comp_const _ _)
    apply congrArg Over.Hom.left (show j₀ ≫ a = b₀ from ?_)
    apply CartesianIntervalCorrespondence.probeEquiv_ext G
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_base, ha,
        CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change SSet.ι₀ ≫ ν.h = (printedYonedaEmbedding C ≫ M.sourceInclusion) ≫
        CartesianIntervalCorrespondence.sourceCoordinate G
      rw [ν.h₀, Category.assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate,
        Category.comp_id]
    · exact ((CartesianIntervalCorrespondence.colored_zero _).symm ▸
        SSet.Subcomplex.isInitialBot).hom_ext _ _
  · let c₁ : L.obj C ⟶ (Δ[1] : SSet.{u + 1}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let j₁ : Over.mk c₁ ⟶ A := Over.homMk SSet.ι₁ (by simp [A, c₁, SSet.ι₁])
    let b₁ : Over.mk c₁ ⟶ CartesianIntervalCorrespondence.totalOver G :=
      Over.homMk (L.map f ≫ printedYonedaEmbedding C' ≫ M.targetInclusion) (by
        change (L.map f ≫ printedYonedaEmbedding C' ≫ M.targetInclusion) ≫ M.projection = c₁
        rw [Category.assoc, Category.assoc, IntervalCorrespondence.targetInclusion,
          Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const,
          SSet.comp_const])
    apply congrArg Over.Hom.left (show j₁ ≫ a = b₁ from ?_)
    apply CartesianIntervalCorrespondence.probeEquiv_ext G
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_base, ha,
        CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change SSet.ι₁ ≫ ν.h = (L.map f ≫ printedYonedaEmbedding C' ≫ M.targetInclusion) ≫
        CartesianIntervalCorrespondence.sourceCoordinate G
      rw [ν.h₁, Category.assoc, Category.assoc,
        CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_label, ha]
      have hb₁ : b₁ = Over.homMk ((L.map f ≫ printedYonedaEmbedding C') ≫ M.targetInclusion) (by
          change ((L.map f ≫ printedYonedaEmbedding C') ≫ M.targetInclusion) ≫ M.projection = c₁
          rw [Category.assoc, Category.assoc, IntervalCorrespondence.targetInclusion,
            Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const,
            SSet.comp_const]) := by
        apply Over.OverMorphism.ext; exact (Category.assoc _ _ _).symm
      rw [hb₁, targetInclusion_label G (L.map f ≫ printedYonedaEmbedding C')]
      have hColor : CartesianIntervalCorrespondence.coloredMap j₁ ≫ (coloredSndIso (L.obj C)).hom =
          (CartesianIntervalCorrespondence.colored (Over.mk c₁)).ι := by
        dsimp only [coloredSndIso]
        rw [CartesianIntervalCorrespondence.coloredMap_ι_assoc]
        change (CartesianIntervalCorrespondence.colored (Over.mk c₁)).ι ≫
          SSet.ι₁ ≫ fst (L.obj C) Δ[1] = _
        simp [SSet.ι₁]
      change CartesianIntervalCorrespondence.coloredMap j₁ ≫ (coloredSndIso (L.obj C)).hom ≫
          L.map f ≫ printedYonedaEmbedding C' = _
      rw [← Category.assoc, hColor]

private theorem naturalityCylinder_sourceCoordinate {C C' : SSet.{u}} (f : C ⟶ C') :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    (naturalityCylinder f).hom ≫ CartesianIntervalCorrespondence.sourceCoordinate G =
      (printedYonedaNaturality f).h := by
  intro L G
  dsimp only [naturalityCylinder]
  let A : Over (Δ[1] : SSet.{u + 1}) := Over.mk (snd (L.obj C) (Δ[1] : SSet.{u + 1}))
  let pr : CartesianIntervalCorrespondence.Probe G A :=
    ⟨(printedYonedaNaturality f).h,
      (coloredSndIso (L.obj C)).hom ≫ L.map f ≫ printedYonedaEmbedding C', by
      rw [← coloredSndIso_hom_ι₁, Category.assoc, (printedYonedaNaturality f).h₁,
        Category.assoc, Category.assoc]⟩
  exact (CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate G
    ((CartesianIntervalCorrespondence.probeEquiv G A).symm pr)).symm.trans
    (congrArg CartesianIntervalCorrespondence.Probe.base (Equiv.apply_symm_apply _ pr))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_iso_unit_to_naturality {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C')
    (a : C _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let PC := printedPresheaves C
    let PC' := printedPresheaves C'
    let ν := printedYonedaNaturality f
    let νa := Edge.ofSimplicialObjectHomotopy ν.toSimplicialObjectHomotopy (ULift.up a)
    ∃ (Pf : PC ⟶ PC') (η : AdjunctionUnitTransformation Pf G)
      (Fcyl : M.Cylinder M.sourceInclusion (Pf ≫ M.targetInclusion))
      (eβ : Edge (Pf.app (op ⦋0⦌) (printedYonedaVertex a))
        (printedYonedaVertex (f.app (op ⦋0⦌) a)))
      (σ : (Δ[2] : SSet.{u + 1}) ⟶ PC),
      Fcyl.hom ≫ CartesianIntervalCorrespondence.sourceCoordinate G = η.h ∧
      (∀ y : PC _⦋0⦌,
        IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ Fcyl.hom)) ∧
      IsIso (SSet.HomotopyCategory.homMk eβ) ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm (η.component (printedYonedaVertex a)).edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eβ.edge ≫ G ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm νa.edge := by
  intro L G M PC PC' ν νa
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : PC'.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Pf, hAdj, _, _⟩ := exists_presheafRestriction_leftAdjoint f
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Pf G).1 hAdj
  obtain ⟨Fcyl, A_tri, h₂_tri, h₀_tri, h₁_tri, hFsrc⟩ := exists_unitCylinder η
  have hco : ∀ y : PC _⦋0⦌,
      IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ Fcyl.hom) :=
    (isUnit_iff_cylinderComponent_isCocartesian η Fcyl A_tri h₂_tri h₀_tri h₁_tri).1 hη
  have hνGBij : ∀ (Y : PC' _⦋0⦌),
      Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
            SSet.HomotopyCategory.mk Y) ↦
          SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α) := by
    intro Y
    have hEq : (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
          SSet.HomotopyCategory.mk Y) ↦ yonedaIdentityEval a
        (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α)) =
        fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
          SSet.HomotopyCategory.mk Y) ↦ cast (by
          have hGev : G ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u} =
              evalAtVertex (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) spaces.{u} := by
            dsimp only [G]
            rw [ParametrizedFatOvercategory.pre_eval]
            rfl
          change spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk Y)) =
            spacesπ₀.obj ((SSet.mapHomotopyCategory _).obj (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) Y)))
          rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk]
          exact congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z))
            (ConcreteCategory.congr_hom (NatTrans.congr_app hGev.symm (op ⦋0⦌)) Y))
          (yonedaIdentityEval (f.app (op ⦋0⦌) a) α) := by
      funext α
      exact yonedaIdentityEval_naturality f a Y α
    have hRight : Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
          SSet.HomotopyCategory.mk Y) ↦ yonedaIdentityEval a
        (SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α)) := by
      rw [hEq]
      exact (Equiv.cast _).bijective.comp (bijective_yonedaIdentityEval (f.app (op ⦋0⦌) a) _)
    exact (Function.Bijective.of_comp_iff' (bijective_yonedaIdentityEval a _) _).1
      (show Function.Bijective (_ ∘ _) from hRight)
  have hΦ₁ : ∀ (Y : PC' _⦋0⦌),
      Function.Bijective (fun (β : SSet.HomotopyCategory.mk (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) ⟶
            SSet.HomotopyCategory.mk Y) ↦
          SSet.HomotopyCategory.homMk (η.component (printedYonedaVertex a)) ≫ mapMkHom G β) :=
    fun Y ↦ bijective_unit_mapMkHom η hη (printedYonedaVertex a) Y
  obtain ⟨β₀, hβ₀⟩ := (hΦ₁ (printedYonedaVertex (f.app (op ⦋0⦌) a))).2 (SSet.HomotopyCategory.homMk νa)
  dsimp only at hβ₀
  have hPreBij : ∀ (Y : PC'.HomotopyCategory),
      Function.Bijective (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶ Y) ↦
        β₀ ≫ α) := by
    intro Y
    induction Y using SSet.HomotopyCategory.rec with
    | mk Y =>
      have hComp : ((fun (β : SSet.HomotopyCategory.mk (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) ⟶
            SSet.HomotopyCategory.mk Y) ↦
          SSet.HomotopyCategory.homMk (η.component (printedYonedaVertex a)) ≫ mapMkHom G β) ∘
          (fun (α : SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)) ⟶
            SSet.HomotopyCategory.mk Y) ↦ β₀ ≫ α)) =
          fun α ↦ SSet.HomotopyCategory.homMk νa ≫ mapMkHom G α := by
        funext α
        dsimp only [Function.comp_def]
        rw [mapMkHom_comp, ← Category.assoc, hβ₀]
      exact (Function.Bijective.of_comp_iff' (hΦ₁ Y) _).1 (hComp.symm ▸ hνGBij Y)
  obtain ⟨invβ, hinvβ⟩ := (hPreBij (SSet.HomotopyCategory.mk (Pf.app (op ⦋0⦌) (printedYonedaVertex a)))).2 (𝟙 _)
  dsimp only at hinvβ
  have hinvβ' : invβ ≫ β₀ = 𝟙 _ :=
    (hPreBij (SSet.HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) a)))).1 (by
      dsimp only
      rw [← Category.assoc, hinvβ, Category.id_comp, Category.comp_id])
  have hIsoβ₀ : IsIso β₀ := ⟨⟨invβ, hinvβ, hinvβ'⟩⟩
  obtain ⟨eβ, heβ⟩ := exists_edge_of_homotopyCategory_hom β₀
  have hIso_eβ : IsIso (SSet.HomotopyCategory.homMk eβ) := heβ.symm ▸ hIsoβ₀
  have hCompMk : SSet.HomotopyCategory.homMk (η.component (printedYonedaVertex a)) ≫
      SSet.HomotopyCategory.homMk (eβ.map G) = SSet.HomotopyCategory.homMk νa := by
    rw [← mapMkHom_homMk, heβ, hβ₀]
  obtain ⟨cσ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompMk
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ PC := SSet.yonedaEquiv.symm cσ.simplex
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm (η.component (printedYonedaVertex a)).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cσ.d₂
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eβ.edge ≫ G := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact cσ.d₀
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm νa.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cσ.d₁
  exact ⟨Pf, η, Fcyl, eβ, σ, hFsrc, hco, hIso_eβ, hσ2, hσ0, hσ1⟩

set_option backward.isDefEq.respectTransparency false in
private theorem naturalityTriangle_face1 {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') (a : C _⦋0⦌)
    {Pf : printedPresheaves C ⟶ printedPresheaves C'}
    (eβ : Edge (Pf.app (op ⦋0⦌) (printedYonedaVertex a))
      (printedYonedaVertex (f.app (op ⦋0⦌) a)))
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ printedPresheaves C)
    (hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm eβ.edge ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
    (hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm
      (Edge.ofSimplicialObjectHomotopy (printedYonedaNaturality f).toSimplicialObjectHomotopy
        (ULift.up a)).edge) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let B : Over (Δ[1] : SSet.{u + 1}) :=
      Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1])
    let prτ : CartesianIntervalCorrespondence.Probe G B :=
      ⟨σ, coloredSigma1Iso.hom ≫ SSet.yonedaEquiv.symm eβ.edge, by
        rw [Category.assoc, ← hσ0, ← Category.assoc, coloredSigma1Iso_hom_δ0]⟩
    stdSimplex.δ (1 : Fin 3) ≫ ((CartesianIntervalCorrespondence.probeEquiv G B).symm prτ).left =
      IntervalCorrespondence.intervalEdge (ULift.up a : (L.obj C) _⦋0⦌) ≫
        (naturalityCylinder f).hom := by
  intro L G B prτ
  let M := CartesianIntervalCorrespondence.correspondence G
  let ν := printedYonedaNaturality f
  let x : (L.obj C) _⦋0⦌ := ULift.up a
  let aτ := (CartesianIntervalCorrespondence.probeEquiv G B).symm prτ
  have haτ : CartesianIntervalCorrespondence.probeEquiv G B aτ = prτ := Equiv.apply_symm_apply _ _
  have hIsoPt1 : IsIso (CartesianIntervalCorrespondence.coloredMap pt1Over.{u + 1}) :=
    isIso_coloredMap_pt1Over
  have hδ1σ1 : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 Δ[1] := by
    rw [← stdSimplex.map_id ⦋1⦌]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      stdSimplex.map (𝟙 ⦋1⦌)
    rw [← Functor.map_comp]; congr 1
    apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k <;> decide
  let j₁ : Over.mk (𝟙 (Δ[1] : SSet.{u + 1})) ⟶ B := Over.homMk (stdSimplex.δ (1 : Fin 3)) hδ1σ1
  let eν : Over.mk (𝟙 (Δ[1] : SSet.{u + 1})) ⟶ CartesianIntervalCorrespondence.totalOver G :=
    Over.homMk (IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom) (by
      change (IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom) ≫ M.projection = 𝟙 Δ[1]
      rw [Category.assoc, (naturalityCylinder f).over, IntervalCorrespondence.intervalEdge,
        CartesianMonoidalCategory.lift_snd])
  apply congrArg Over.Hom.left (show j₁ ≫ aτ = eν from ?_)
  apply CartesianIntervalCorrespondence.probeEquiv_ext G
  · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_base, haτ,
      CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
    change stdSimplex.δ (1 : Fin 3) ≫ σ =
      (IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom) ≫
        CartesianIntervalCorrespondence.sourceCoordinate G
    rw [hσ1, Category.assoc, naturalityCylinder_sourceCoordinate,
      ← simplicialHomotopy_component_yoneda ν x]
  · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_label, haτ]
    have hColor1 : CartesianIntervalCorrespondence.coloredMap j₁ ≫ coloredSigma1Iso.hom =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      apply (cancel_mono (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])).1
      rw [Category.assoc, coloredSigma1Iso_hom_δ0, CartesianIntervalCorrespondence.coloredMap_ι]
      change (CartesianIntervalCorrespondence.colored (Over.mk (𝟙 (Δ[1] : SSet.{u + 1})))).ι ≫
          stdSimplex.δ (1 : Fin 3) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
      have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
        rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
      rw [hδ, ← Category.assoc]
      congr 1
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      ext d ⟨z, hz⟩
      apply stdSimplex.ext
      intro k
      have hmem := (stdSimplex.mem_face_iff _ _).1 hz k
      exact Finset.mem_singleton.1 hmem
    change CartesianIntervalCorrespondence.coloredMap j₁ ≫ coloredSigma1Iso.hom ≫
        SSet.yonedaEquiv.symm eβ.edge =
      (CartesianIntervalCorrespondence.probeEquiv G _ eν).label
    rw [← Category.assoc, hColor1, Category.assoc]
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eβ.edge =
        SSet.const (printedYonedaVertex (f.app (op ⦋0⦌) a)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact eβ.tgt_eq
    rw [hTgt, SSet.comp_const]
    apply (cancel_epi (CartesianIntervalCorrespondence.coloredMap pt1Over.{u + 1})).1
    rw [← CartesianIntervalCorrespondence.probeEquiv_precomp_label, SSet.comp_const]
    have hCompPt1 : pt1Over ≫ eν =
        Over.homMk (SSet.const (printedYonedaVertex (f.app (op ⦋0⦌) a)) ≫ M.targetInclusion) (by
          change (SSet.const _ ≫ M.targetInclusion) ≫ M.projection = _
          rw [Category.assoc, IntervalCorrespondence.targetInclusion, Category.assoc,
            pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]; rfl) := by
      apply Over.OverMorphism.ext
      change stdSimplex.δ (0 : Fin 2) ≫
          IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom =
        SSet.const (printedYonedaVertex (f.app (op ⦋0⦌) a)) ≫ M.targetInclusion
      have hEnd : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x =
          SSet.const x ≫ IntervalCorrespondence.intervalFace (L.obj C) 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
          rw [SSet.const_comp]; rfl
        · dsimp only [L]
          simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            Category.assoc, CartesianMonoidalCategory.lift_snd, stdSimplex.δ_zero_eq_const,
            Category.comp_id, SSet.comp_const]
      rw [← Category.assoc, hEnd, Category.assoc, (naturalityCylinder f).atTarget,
        ← Category.assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp]
      rfl
    rw [hCompPt1, targetInclusion_label G (SSet.const (printedYonedaVertex (f.app (op ⦋0⦌) a))),
      SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_naturality_triangle {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') (a : C _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let PC := printedPresheaves C
    let PC' := printedPresheaves C'
    ∃ (Pf : PC ⟶ PC') (Fcyl : M.Cylinder M.sourceInclusion (Pf ≫ M.targetInclusion))
      (eβ : Edge (Pf.app (op ⦋0⦌) (printedYonedaVertex a))
        (printedYonedaVertex (f.app (op ⦋0⦌) a)))
      (τ : (Δ[2] : SSet.{u + 1}) ⟶ M.total),
      (∀ y : PC _⦋0⦌,
        IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ Fcyl.hom)) ∧
      IsIso (SSet.HomotopyCategory.homMk eβ) ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ =
        IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ =
        IntervalCorrespondence.intervalEdge (ULift.up a : (L.obj C) _⦋0⦌) ≫
          (naturalityCylinder f).hom := by
  intro L G M PC PC'
  obtain ⟨Pf, η, Fcyl, eβ, σ, hFsrc, hco, hIso_eβ, hσ2, hσ0, hσ1⟩ :=
    exists_iso_unit_to_naturality f a
  let B : Over (Δ[1] : SSet.{u + 1}) := Over.mk (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1])
  let prτ : CartesianIntervalCorrespondence.Probe G B :=
    ⟨σ, coloredSigma1Iso.hom ≫ SSet.yonedaEquiv.symm eβ.edge, by
      rw [Category.assoc, ← hσ0, ← Category.assoc, coloredSigma1Iso_hom_δ0]⟩
  let aτ := (CartesianIntervalCorrespondence.probeEquiv G B).symm prτ
  have haτ : CartesianIntervalCorrespondence.probeEquiv G B aτ = prτ := Equiv.apply_symm_apply _ _
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ M.total := aτ.left
  have hIsoPt1 : IsIso (CartesianIntervalCorrespondence.coloredMap pt1Over.{u + 1}) :=
    isIso_coloredMap_pt1Over
  have hFace2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
      IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom := by
    have hδ2σ1 : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) =
        𝟙 Δ[1] := by
      rw [← stdSimplex.map_id ⦋1⦌]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        stdSimplex.map (𝟙 ⦋1⦌)
      rw [← Functor.map_comp]; congr 1
      apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k <;> decide
    let j₂ : Over.mk (𝟙 (Δ[1] : SSet.{u + 1})) ⟶ B := Over.homMk (stdSimplex.δ (2 : Fin 3)) hδ2σ1
    let eF : Over.mk (𝟙 (Δ[1] : SSet.{u + 1})) ⟶ CartesianIntervalCorrespondence.totalOver G :=
      Over.homMk (IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom) (by
        change (IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom) ≫ M.projection = 𝟙 Δ[1]
        rw [Category.assoc, Fcyl.over, IntervalCorrespondence.intervalEdge,
          CartesianMonoidalCategory.lift_snd])
    apply congrArg Over.Hom.left (show j₂ ≫ aτ = eF from ?_)
    apply CartesianIntervalCorrespondence.probeEquiv_ext G
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_base, haτ,
        CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change stdSimplex.δ (2 : Fin 3) ≫ σ =
        (IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom) ≫
          CartesianIntervalCorrespondence.sourceCoordinate G
      rw [hσ2, Category.assoc, hFsrc, ← η.component_yoneda (printedYonedaVertex a)]
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_label, haτ]
      have hColor2 : CartesianIntervalCorrespondence.coloredMap j₂ ≫ coloredSigma1Iso.hom =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
        apply (cancel_mono (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])).1
        rw [Category.assoc, coloredSigma1Iso_hom_δ0, CartesianIntervalCorrespondence.coloredMap_ι]
        change (CartesianIntervalCorrespondence.colored (Over.mk (𝟙 (Δ[1] : SSet.{u + 1})))).ι ≫
            stdSimplex.δ (2 : Fin 3) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
        have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
            stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
          rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
          apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k; rfl
        rw [hδ, ← Category.assoc]
        congr 1
        rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        ext d ⟨z, hz⟩
        apply stdSimplex.ext
        intro k
        have hmem := (stdSimplex.mem_face_iff _ _).1 hz k
        exact Finset.mem_singleton.1 hmem
      change CartesianIntervalCorrespondence.coloredMap j₂ ≫ coloredSigma1Iso.hom ≫
          SSet.yonedaEquiv.symm eβ.edge =
        (CartesianIntervalCorrespondence.probeEquiv G _ eF).label
      rw [← Category.assoc, hColor2, Category.assoc]
      have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eβ.edge =
          SSet.const (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact eβ.src_eq
      rw [hSrc, SSet.comp_const]
      apply (cancel_epi (CartesianIntervalCorrespondence.coloredMap pt1Over.{u + 1})).1
      rw [← CartesianIntervalCorrespondence.probeEquiv_precomp_label, SSet.comp_const]
      have hCompPt1 : pt1Over ≫ eF =
          Over.homMk (SSet.const (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) ≫ M.targetInclusion) (by
            change (SSet.const _ ≫ M.targetInclusion) ≫ M.projection = _
            rw [Category.assoc, IntervalCorrespondence.targetInclusion, Category.assoc,
              pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]; rfl) := by
        apply Over.OverMorphism.ext
        change stdSimplex.δ (0 : Fin 2) ≫
            IntervalCorrespondence.intervalEdge (printedYonedaVertex a) ≫ Fcyl.hom =
          SSet.const (Pf.app (op ⦋0⦌) (printedYonedaVertex a)) ≫ M.targetInclusion
        have hEnd : stdSimplex.δ (0 : Fin 2) ≫
            IntervalCorrespondence.intervalEdge (printedYonedaVertex a) =
            SSet.const (printedYonedaVertex a) ≫ IntervalCorrespondence.intervalFace PC 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
              Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
            rw [SSet.const_comp]; rfl
          · dsimp only [PC, printedPresheaves]
            simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
              Category.assoc, CartesianMonoidalCategory.lift_snd, stdSimplex.δ_zero_eq_const,
              Category.comp_id, SSet.comp_const]
        rw [← Category.assoc, hEnd, Category.assoc, Fcyl.atTarget, ← Category.assoc, SSet.const_comp]
      rw [hCompPt1, targetInclusion_label G (SSet.const (Pf.app (op ⦋0⦌) (printedYonedaVertex a))),
        SSet.comp_const]
  have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion := by
    have hδ0σ1 : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.σ 1)) = _
      rw [SSet.yonedaEquiv_map, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro k; fin_cases k <;> decide
    let j₀ : Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ⟶ B :=
      Over.homMk (stdSimplex.δ (0 : Fin 3)) hδ0σ1
    let eθ : Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ⟶
        CartesianIntervalCorrespondence.totalOver G :=
      Over.homMk (SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion) (by
        change (SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion) ≫ M.projection = _
        rw [Category.assoc, IntervalCorrespondence.targetInclusion, Category.assoc,
          pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]; rfl)
    apply congrArg Over.Hom.left (show j₀ ≫ aτ = eθ from ?_)
    apply CartesianIntervalCorrespondence.probeEquiv_ext G
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_base, haτ,
        CartesianIntervalCorrespondence.probeEquiv_base_eq_comp_sourceCoordinate]
      change stdSimplex.δ (0 : Fin 3) ≫ σ =
        (SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion) ≫
          CartesianIntervalCorrespondence.sourceCoordinate G
      rw [hσ0, Category.assoc, CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]
    · rw [CartesianIntervalCorrespondence.probeEquiv_precomp_label, haτ,
        targetInclusion_label G (SSet.yonedaEquiv.symm eβ.edge)]
      have hColor0 : CartesianIntervalCorrespondence.coloredMap j₀ ≫ coloredSigma1Iso.hom =
          (CartesianIntervalCorrespondence.colored
            (Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]))).ι := by
        apply (cancel_mono (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2])).1
        rw [Category.assoc, coloredSigma1Iso_hom_δ0, CartesianIntervalCorrespondence.coloredMap_ι]
        rfl
      change CartesianIntervalCorrespondence.coloredMap j₀ ≫ coloredSigma1Iso.hom ≫
          SSet.yonedaEquiv.symm eβ.edge = _
      rw [← Category.assoc, hColor0]
  exact ⟨Pf, Fcyl, eβ, τ, hco, hIso_eβ, hFace2, hFace0,
    naturalityTriangle_face1 f a eβ σ hσ0 hσ1⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_naturalityCylinder {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C')
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    IsCocartesianEdge M.projection
      (IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom) := by
  intro L G M
  let PC := printedPresheaves C
  let PC' := printedPresheaves C'
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : PC'.Quasicategory := functorSimplicialSet_quasicategory _ _
  let hCart : IsCartesianFibration M.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration M.projection := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let a : C _⦋0⦌ := x.down
  obtain ⟨Pf, Fcyl, eβ, τ, hco, hIso_eβ, hFace2, hFace0, hFace1⟩ :=
    exists_naturality_triangle f a
  have hCo2 : IsCocartesianEdge M.projection (stdSimplex.δ (2 : Fin 3) ≫ τ) := by
    rw [hFace2]
    exact hco (printedYonedaVertex a)
  have hCo0 : IsCocartesianEdge M.projection (stdSimplex.δ (0 : Fin 3) ≫ τ) := by
    rw [hFace0]
    refine (isCocartesianEdge_iff_shared M.projection _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct M.projection _ ?_)
    have hIsoMap : IsIso (SSet.HomotopyCategory.homMk (eβ.map M.targetInclusion)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      infer_instance
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIsoMap
    have hEdgeEq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm eβ.edge ≫ M.targetInclusion) =
        (eβ.map M.targetInclusion).edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact ⟨inv.ofEq hEdgeEq.symm⟩
  have hFace1' : stdSimplex.δ (1 : Fin 3) ≫ τ =
      IntervalCorrespondence.intervalEdge x ≫ (naturalityCylinder f).hom := hFace1
  rw [← hFace1']
  exact isCocartesianEdge_long_of_first_and_last M.projection τ hCo2 hCo0

/-! ### Section 3: Restriction to representables and HTT Lemma 5.2.6.7 -/

private abbrev repProp₀ {C C' : SSet.{u}} (f : C ⟶ C') :
    ObjectProperty (CartesianIntervalCorrespondence.correspondence
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})).total.HomotopyCategory :=
  let M := CartesianIntervalCorrespondence.correspondence
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
  fun v ↦ SSet.HomotopyCategory.objEquiv v ∈
    Set.range ((printedYonedaEmbedding C ≫ M.sourceInclusion).app (op ⦋0⦌))

private abbrev repProp₁ {C C' : SSet.{u}} (f : C ⟶ C') :
    ObjectProperty (CartesianIntervalCorrespondence.correspondence
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})).total.HomotopyCategory :=
  let M := CartesianIntervalCorrespondence.correspondence
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
  fun v ↦ SSet.HomotopyCategory.objEquiv v ∈
    Set.range ((printedYonedaEmbedding C' ≫ M.targetInclusion).app (op ⦋0⦌))

private abbrev repSubcomplex {C C' : SSet.{u}} (f : C ⟶ C') :=
  fullSubcategory (CartesianIntervalCorrespondence.correspondence
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})).total
    (fun v ↦ repProp₀ f v ∨ repProp₁ f v)

private theorem repProp₀_proj {C C' : SSet.{u}} (f : C ⟶ C') (v) (hv : repProp₀ f v) :
    (CartesianIntervalCorrespondence.correspondence
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})).projection.app (op ⦋0⦌)
      (SSet.HomotopyCategory.objEquiv v) = stdSimplex.obj₀Equiv.symm 0 := by
  let M := CartesianIntervalCorrespondence.correspondence
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
  obtain ⟨c, hc⟩ := hv
  rw [← hc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := M.projection) (g := SSet.const (stdSimplex.obj₀Equiv.symm 0))) (op ⦋0⦌))
    ((printedYonedaEmbedding C ≫ M.source).app (op ⦋0⦌) c)

private theorem repProp₁_proj {C C' : SSet.{u}} (f : C ⟶ C') (v) (hv : repProp₁ f v) :
    (CartesianIntervalCorrespondence.correspondence
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})).projection.app (op ⦋0⦌)
      (SSet.HomotopyCategory.objEquiv v) = stdSimplex.obj₀Equiv.symm 1 := by
  let M := CartesianIntervalCorrespondence.correspondence
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
  obtain ⟨c', hc'⟩ := hv
  rw [← hc']
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := M.projection) (g := SSet.const (stdSimplex.obj₀Equiv.symm 1))) (op ⦋0⦌))
    ((printedYonedaEmbedding C' ≫ M.target).app (op ⦋0⦌) c')

private theorem range_naturalityCylinder_le_repSubcomplex {C C' : SSet.{u}} (f : C ⟶ C') :
    Subcomplex.range (naturalityCylinder f).hom ≤ repSubcomplex f := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨c, t⟩
  obtain ⟨k, ht⟩ : ∃ k : Fin 2, t = stdSimplex.obj₀Equiv.symm k :=
    ⟨stdSimplex.obj₀Equiv t, (Equiv.symm_apply_apply _ _).symm⟩
  subst ht
  fin_cases k
  · left
    refine ⟨c, ?_⟩
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app (naturalityCylinder f).atSource (op ⦋0⦌)) c
    exact h0.symm
  · right
    refine ⟨((SSet.uliftFunctor.{u + 1, u}).map f).app (op ⦋0⦌) c, ?_⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (naturalityCylinder f).atTarget (op ⦋0⦌)) c
    exact h1.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianFibration_repSubcomplex {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C') :
    let G := (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let p₀ : (repSubcomplex f : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) :=
      (repSubcomplex f).ι ≫ M.projection
    IsCocartesianFibration p₀ ∧
      ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ (repSubcomplex f : SSet.{u + 1})),
        IsCocartesianEdge M.projection (e ≫ (repSubcomplex f).ι) → IsCocartesianEdge p₀ e := by
  intro G M p₀
  let L := SSet.uliftFunctor.{u + 1, u}
  let PC := printedPresheaves C
  let PC' := printedPresheaves C'
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : PC'.Quasicategory := functorSimplicialSet_quasicategory _ _
  let p := M.projection
  let hCart : IsCartesianFibration p :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration p := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  let M₀ := repSubcomplex f
  let P_M0 : ObjectProperty M.total.HomotopyCategory := fun v ↦ repProp₀ f v ∨ repProp₁ f v
  have hHornVertexMem : ∀ (m : ℕ) (j : Fin (m + 1)) (hm : 2 ≤ m)
      (v : (Δ[m] : SSet.{u + 1}) _⦋0⦌), v ∈ (horn m j).obj (op ⦋0⦌) := by
    intro m j hm v
    let k : Fin (m + 1) := stdSimplex.obj₀Equiv v
    have hjlt := j.isLt
    have hklt := k.isLt
    have h2 : ∃ a : Fin (m + 1), a ≠ j ∧ a ≠ k := by
      by_cases hj0 : j.val = 0
      · by_cases hk1 : k.val = 1
        · exact ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · by_cases hk0 : k.val = 0
        · by_cases hj1 : j.val = 1
          · exact ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨a, haj, hak⟩ := h2
    refine (SSet.mem_horn_iff_notMem_range v j).2 ⟨a, haj, ?_⟩
    rintro ⟨t, ht⟩
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0
    exact hak ht.symm
  have hp₀_inner : InnerFibration p₀ := by
    rw [SSet.innerFibration_iff]
    intro K K' i hi
    cases hi with
    | intro j h0 hn =>
      rename_i m
      refine ⟨fun {d c} sq ↦ ?_⟩
      have sqM : CommSq (d ≫ M₀.ι) (horn (m + 2) j).ι p c :=
        ⟨by rw [Category.assoc]; exact sq.w⟩
      have hrlp := (SSet.innerFibration_iff p).1 inferInstance _ (innerHornInclusions.intro j h0 hn)
      obtain ⟨l⟩ := (hrlp.sq_hasLift sqM).exists_lift
      have hRange : Subcomplex.range l.l ≤ M₀ := by
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hMem := hHornVertexMem (m + 2) j (by omega) v
        have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌)) ⟨v, hMem⟩
        change l.l.app (op ⦋0⦌) v = (d.app (op ⦋0⦌) ⟨v, hMem⟩).val at hFac
        rw [hFac]
        exact (mem_fullSubcategory_obj_zero P_M0 _).1 (d.app (op ⦋0⦌) ⟨v, hMem⟩).property
      refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
      · apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
      · rw [Subcomplex.lift_ι_assoc, l.fac_right]
  have hp₀_cocartEdge : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ (M₀ : SSet.{u + 1})),
      IsCocartesianEdge p (e ≫ M₀.ι) → IsCocartesianEdge p₀ e := by
    intro e he
    apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p₀ e).2
    intro n d c sq hed
    have sqM : CommSq (d ≫ M₀.ι) (horn (0 + n + 2) 0).ι p c :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    have hedM : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (d ≫ M₀.ι) =
        e ≫ M₀.ι := by
      rw [← Category.assoc, hed]
    obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p (e ≫ M₀.ι)).1 he n sqM hedM).exists_lift
    have hRange : Subcomplex.range l.l ≤ M₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hMem := hHornVertexMem (0 + n + 2) 0 (by omega) v
      have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌)) ⟨v, hMem⟩
      change l.l.app (op ⦋0⦌) v = (d.app (op ⦋0⦌) ⟨v, hMem⟩).val at hFac
      rw [hFac]
      exact (mem_fullSubcategory_obj_zero P_M0 _).1 (d.app (op ⦋0⦌) ⟨v, hMem⟩).property
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
    · apply (cancel_mono M₀.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
    · rw [Subcomplex.lift_ι_assoc, l.fac_right]
  refine ⟨?_, hp₀_cocartEdge⟩
  apply (isCocartesianFibration_iff_exists_isCocartesianEdge p₀).2
  refine ⟨hp₀_inner, fun g x hx ↦ ?_⟩
  have hEdgeClass : g = 𝟙 Δ[1] ∨ ∃ i : Fin 2, g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    let φ : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv g)
    have hφ : g = stdSimplex.map φ := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      change φ = stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.{u + 1}.map φ))
      symm; ext t; rfl
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hmono : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide)
    have hConstEq : ∀ (i : Fin 2), φ.toOrderHom 0 = i → φ.toOrderHom 1 = i →
        g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      intro i h0 h1
      rw [hφ]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext t
      have hL : (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.{u + 1}.map φ))).toOrderHom t =
          φ.toOrderHom t := rfl
      have hR : (stdSimplex.objEquiv (SSet.yonedaEquiv
          (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]))).toOrderHom t =
          i := rfl
      rw [hL, hR]
      fin_cases t
      · simpa using congrArg Fin.val h0
      · simpa using congrArg Fin.val h1
    rcases h2 (φ.toOrderHom 0) with h0 | h0 <;> rcases h2 (φ.toOrderHom 1) with h1 | h1
    · exact Or.inr ⟨0, hConstEq 0 h0 h1⟩
    · left; rw [hφ]; have : φ = 𝟙 ⦋1⦌ := by ext t; fin_cases t <;> simp [h0, h1]
      rw [this, CategoryTheory.Functor.map_id]
    · exfalso; rw [h0, h1] at hmono; exact absurd hmono (by decide)
    · exact Or.inr ⟨1, hConstEq 1 h0 h1⟩
  rcases hEdgeClass with rfl | ⟨i, rfl⟩
  · have hx0 : p.app (op ⦋0⦌) (SSet.yonedaEquiv (x ≫ M₀.ι)) = stdSimplex.obj₀Equiv.symm 0 := by
      have h := congrArg SSet.yonedaEquiv (show (x ≫ M₀.ι) ≫ p = stdSimplex.δ (1 : Fin 2) by
        simpa only [Category.assoc, Category.comp_id] using hx)
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
      exact h
    have hmem := (mem_fullSubcategory_obj_zero P_M0 _).1 (SSet.yonedaEquiv x).property
    rcases hmem with ⟨c, hc⟩ | hQ
    · let e : (Δ[1] : SSet.{u + 1}) ⟶ (M₀ : SSet.{u + 1}) :=
        IntervalCorrespondence.intervalEdge c ≫
          Subcomplex.lift (naturalityCylinder f).hom (range_naturalityCylinder_le_repSubcomplex f)
      refine ⟨e, ?_, ?_, ?_⟩
      · apply (cancel_mono M₀.ι).1
        dsimp only [e]
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι]
        have hEnd : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge c =
            SSet.const c ≫ IntervalCorrespondence.intervalFace (L.obj C) 0 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
              Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
            rw [SSet.const_comp]; rfl
          · dsimp only [L]
            simp only [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
              Category.assoc, CartesianMonoidalCategory.lift_snd, stdSimplex.δ_one_eq_const,
              Category.comp_id, SSet.comp_const]
        rw [← Category.assoc, hEnd, Category.assoc, (naturalityCylinder f).atSource,
          SSet.const_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact hc
      · dsimp only [e]
        rw [Category.assoc, Subcomplex.lift_ι_assoc, (naturalityCylinder f).over,
          IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_snd]
      · apply hp₀_cocartEdge e
        dsimp only [e]
        rw [Category.assoc, Subcomplex.lift_ι]
        exact isCocartesianEdge_naturalityCylinder f c
    · exfalso
      have h01 := hx0.symm.trans (repProp₁_proj f _ hQ)
      have h01' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h01
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01'
      exact absurd h01' (by decide)
  · let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ (M₀ : SSet.{u + 1}) := stdSimplex.σ (0 : Fin 1) ≫ x
    have he₀_src : stdSimplex.δ (1 : Fin 2) ≫ e₀ = x := by
      dsimp only [e₀]
      rw [← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1)) (𝟙 _),
        Category.id_comp]
    have he₀_p : e₀ ≫ p₀ = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      dsimp only [e₀]
      rw [Category.assoc, hx, ← Category.assoc, SSet.comp_const]
    have he₀_co : IsCocartesianEdge p₀ e₀ := by
      apply hp₀_cocartEdge e₀
      have hEq : e₀ ≫ M₀.ι = stdSimplex.σ (0 : Fin 1) ≫ (x ≫ M₀.ι) := Category.assoc _ _ _
      rw [hEq]
      refine (isCocartesianEdge_iff_shared p _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _ ?_)
      have hEdgeEq : SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ (x ≫ M₀.ι)) =
          (Edge.id (SSet.yonedaEquiv (x ≫ M₀.ι))).edge := by
        rw [SSet.stdSimplex.yonedaEquiv_σ_comp]
        rfl
      have hIdIso : IsIso (SSet.HomotopyCategory.homMk (Edge.id (SSet.yonedaEquiv (x ≫ M₀.ι)))) := by
        rw [SSet.HomotopyCategory.homMk_id]
        infer_instance
      obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIdIso
      exact ⟨inv.ofEq hEdgeEq.symm⟩
    exact ⟨e₀, he₀_src, he₀_p, he₀_co⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isPointwiseRelativeLeftKanExtension_repProp₀ {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    let G := (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let U := CartesianIntervalCorrespondence.sourceCoordinate G ≫ H
    PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension (repProp₀ f)
      ((fullSubcategory M.total (repProp₀ f)).ι ≫ U) (terminal.from X) (terminal.from M.total) U := by
  intro G M U
  let L := SSet.uliftFunctor.{u + 1, u}
  let PC := printedPresheaves C
  let jC := printedYonedaEmbedding C
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let p := M.projection
  let hCart : IsCartesianFibration p :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration p := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  let P₀ := repProp₀ f
  let P₁ : ObjectProperty M.total.HomotopyCategory := LeftKanExtension.zeroVertices p
  have hP0_le_P1 : P₀ ≤ P₁ := fun v hv ↦ repProp₀_proj f v hv
  have : Mono M.sourceInclusion := by
    change Mono (M.source ≫ pullback.fst _ _)
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      ⟨fun g₁ g₂ _ ↦ stdSimplex.isTerminalObj₀.hom_ext g₁ g₂⟩
    exact mono_comp _ _
  have hU_P1 := (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p U).1
    (isLeftKanFromZeroFiber_sourceCoordinate G H)
  have hH_PLK : FullInclusionKanExtension.IsPointwiseLeftKan
      (printedYonedaRepresentativeVertices C) H :=
    PresheafUniversalProperty.isPointwiseLeftKan_of_preservesSmallColimits C hH
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  let S₁ := (fullSubcategory M.total P₁ : SSet.{u + 1})
  let : S₁.Quasicategory := fullSubcategory_quasicategory P₁
  let eP1 : PC ≅ S₁ := asIso M.source ≪≫ LeftKanExtension.zeroFiberIsoFullSubcategory p
  have heP1_ι : eP1.hom ≫ (fullSubcategory M.total P₁).ι = M.sourceInclusion := by
    dsimp only [eP1, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, LeftKanExtension.zeroFiberIsoFullSubcategory_hom_ι]
  have heP1_U : eP1.hom ≫ ((fullSubcategory M.total P₁).ι ≫ U) = H := by
    rw [← Category.assoc, heP1_ι]
    dsimp only [U]
    rw [← Category.assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate,
      Category.id_comp]
  let Q₀ : ObjectProperty S₁.HomotopyCategory :=
    P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory M.total P₁).ι)
  have hMiddle : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q₀
      ((fullSubcategory S₁ Q₀).ι ≫ ((fullSubcategory M.total P₁).ι ≫ U))
      (terminal.from X) ((fullSubcategory M.total P₁).ι ≫ terminal.from M.total)
      ((fullSubcategory M.total P₁).ι ≫ U) := by
    refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun z ↦ ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    let x : PC _⦋0⦌ := eP1.inv.app (op ⦋0⦌) z
    have hxz : eP1.hom.app (op ⦋0⦌) x = z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app eP1.inv_hom_id (op ⦋0⦌)) z
    let P_rep := printedYonedaRepresentativeVertices C
    have hSub : ∀ (w : PC _⦋0⦌), P_rep (SSet.HomotopyCategory.mk w) ↔
        Q₀ (SSet.HomotopyCategory.mk (eP1.hom.app (op ⦋0⦌) w)) := by
      intro w
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heP1_ι (op ⦋0⦌)) w
        change (jC ≫ M.sourceInclusion).app (op ⦋0⦌) c =
          (eP1.hom ≫ (fullSubcategory M.total P₁).ι).app (op ⦋0⦌) w
        rw [h1]
        exact congrArg (M.sourceInclusion.app (op ⦋0⦌)) hc
      · rintro ⟨c, hc⟩
        have hEq : (SSet.const (jC.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u + 1}) ⟶ PC) ≫ M.sourceInclusion =
            SSet.const w ≫ M.sourceInclusion := by
          rw [SSet.const_comp, SSet.const_comp]
          change SSet.const ((jC ≫ M.sourceInclusion).app (op ⦋0⦌) c) =
            SSet.const ((eP1.hom ≫ (fullSubcategory M.total P₁).ι).app (op ⦋0⦌) w)
          rw [hc]; rfl
        have hConst := (cancel_mono M.sourceInclusion).1 hEq
        have hVal : jC.app (op ⦋0⦌) c = w := by
          simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hConst
        exact ⟨c, hVal⟩
    have hxe : SSet.yonedaEquiv.symm x ≫ eP1.hom = SSet.yonedaEquiv.symm z := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxz]
    have hzx : SSet.yonedaEquiv.symm z ≫ eP1.inv = SSet.yonedaEquiv.symm x := by
      rw [← hxe, Category.assoc, eP1.hom_inv_id, Category.comp_id]
    let eOver : simplicialOvercategory (SSet.yonedaEquiv.symm x) ≅
        simplicialOvercategory (SSet.yonedaEquiv.symm z) :=
      { hom := simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) eP1.hom
          (by rw [Category.id_comp, hxe])
        inv := simplicialOvercategoryChange (SSet.yonedaEquiv.symm z) (𝟙 Δ[0]) eP1.inv
          (by rw [Category.id_comp, hzx])
        hom_inv_id := by
          apply (simplicialOvercategoryHomEquiv _ _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_change,
            ← Category.id_comp (simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) _ _ _),
            simplicialOvercategoryHomEquiv_change]
          have hId : simplicialJoinBifunctor.map
              (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm x)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
              𝟙 _ := CategoryTheory.Functor.map_id simplicialJoinBifunctor (_, _)
          rw [hId, Category.id_comp, Category.assoc, Category.assoc, Category.id_comp,
            eP1.hom_inv_id, Category.comp_id]
        inv_hom_id := by
          apply (simplicialOvercategoryHomEquiv _ _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_change,
            ← Category.id_comp (simplicialOvercategoryChange (SSet.yonedaEquiv.symm z) _ _ _),
            simplicialOvercategoryHomEquiv_change]
          have hId : simplicialJoinBifunctor.map
              (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm z)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
              𝟙 _ := CategoryTheory.Functor.map_id simplicialJoinBifunctor (_, _)
          rw [hId, Category.id_comp, Category.assoc, Category.assoc, Category.id_comp,
            eP1.inv_hom_id, Category.comp_id] }
    let eSub : (fullSubcategory PC P_rep : SSet.{u + 1}) ≅ (fullSubcategory S₁ Q₀ : SSet.{u + 1}) :=
      { hom := Subcomplex.lift ((fullSubcategory PC P_rep).ι ≫ eP1.hom)
          (range_le_fullSubcategory_of_vertices _ _ fun w ↦
            (hSub w.val).1 ((mem_fullSubcategory_obj_zero P_rep w.val).1 w.property))
        inv := Subcomplex.lift ((fullSubcategory S₁ Q₀).ι ≫ eP1.inv)
          (range_le_fullSubcategory_of_vertices _ _ fun w ↦ by
            have hw := (mem_fullSubcategory_obj_zero Q₀ w.val).1 w.property
            have hweq : eP1.hom.app (op ⦋0⦌) (eP1.inv.app (op ⦋0⦌) w.val) = w.val :=
              ConcreteCategory.congr_hom (NatTrans.congr_app eP1.inv_hom_id (op ⦋0⦌)) w.val
            exact (hSub _).2 (hweq.symm ▸ hw))
        hom_inv_id := by
          apply (cancel_mono (fullSubcategory PC P_rep).ι).1
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
            Category.assoc, eP1.hom_inv_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply (cancel_mono (fullSubcategory S₁ Q₀).ι).1
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
            Category.assoc, eP1.inv_hom_id, Category.comp_id, Category.id_comp] }
    have hOverProj : eOver.hom ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm z) =
        simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) ≫ eP1.hom :=
      simplicialOvercategoryChange_projection _ _ _ _
    have hOverProjInv : eOver.inv ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
        simplicialOvercategoryProjection (SSet.yonedaEquiv.symm z) ≫ eP1.inv :=
      simplicialOvercategoryChange_projection _ _ _ _
    let eLink : PointwiseKanExtension.commaLink P_rep x ≅ PointwiseKanExtension.commaLink Q₀ z :=
      { hom := pullback.lift (pullback.fst _ _ ≫ eOver.hom) (pullback.snd _ _ ≫ eSub.hom) (by
          rw [Category.assoc, hOverProj, Category.assoc, Subcomplex.lift_ι,
            ← Category.assoc, pullback.condition, Category.assoc])
        inv := pullback.lift (pullback.fst _ _ ≫ eOver.inv) (pullback.snd _ _ ≫ eSub.inv) (by
          rw [Category.assoc, hOverProjInv, Category.assoc, Subcomplex.lift_ι,
            ← Category.assoc, pullback.condition, Category.assoc])
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
    have hConeEq : simplicialJoinBifunctor.map (eLink.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        PointwiseKanExtension.inducedCommaCone Q₀ ((fullSubcategory M.total P₁).ι ≫ U) z =
        PointwiseKanExtension.inducedCommaCone P_rep H x := by
      rw [← heP1_U]
      have hEval : simplicialJoinBifunctor.map (eLink.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          PointwiseKanExtension.linkEvaluation (fullSubcategory S₁ Q₀).ι (SSet.yonedaEquiv.symm z) =
          PointwiseKanExtension.linkEvaluation (fullSubcategory PC P_rep).ι (SSet.yonedaEquiv.symm x) ≫
            eP1.hom := by
        rw [PointwiseKanExtension.linkEvaluation_on_probe]
        dsimp only [eLink]
        rw [pullback.lift_fst, simplicialOvercategoryHomEquiv_change]
        change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      dsimp only [PointwiseKanExtension.inducedCommaCone]
      rw [← Category.assoc, hEval, Category.assoc]
    have : IsIso eLink.hom := eLink.isIso_hom
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eLink.hom) _).2
    rw [hConeEq]
    exact hH_PLK x
  exact (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_middleExtension
    hP0_le_P1 U (terminal.from X) (terminal.from M.total) hMiddle).1 hU_P1

set_option backward.isDefEq.respectTransparency false in
private theorem exists_commaLinkIso_repSubcomplex {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] (f : C ⟶ C')
    (x : (repSubcomplex f : SSet.{u + 1}) _⦋0⦌) :
    let G := (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let M₀ := repSubcomplex f
    let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ M.projection
    let Q_zero := LeftKanExtension.zeroVertices p₀
    ∃ e : PointwiseKanExtension.commaLink Q_zero x ≅
        PointwiseKanExtension.commaLink (repProp₀ f) x.val,
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          PointwiseKanExtension.linkEvaluation (fullSubcategory M.total (repProp₀ f)).ι
            (SSet.yonedaEquiv.symm x.val) =
        PointwiseKanExtension.linkEvaluation (fullSubcategory _ Q_zero).ι
          (SSet.yonedaEquiv.symm x) ≫ M₀.ι := by
  intro G M M₀ p₀ Q_zero
  let P₀ := repProp₀ f
  let P_M0 : ObjectProperty M.total.HomotopyCategory := fun v ↦ repProp₀ f v ∨ repProp₁ f v
  have hSubM0 : ∀ (y : (M₀ : SSet.{u + 1}) _⦋0⦌),
      Q_zero (SSet.HomotopyCategory.mk y) ↔ P₀ (SSet.HomotopyCategory.mk y.val) := by
    intro y
    constructor
    · intro hy
      have hmem := (mem_fullSubcategory_obj_zero P_M0 y.val).1 y.property
      rcases hmem with hP0 | hQ1
      · exact hP0
      · exfalso
        have h01 := hy.symm.trans (repProp₁_proj f _ hQ1)
        have h01' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h01
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01'
        exact absurd h01' (by decide)
    · intro hP0
      exact repProp₀_proj f _ hP0
  have hSubF : Subcomplex.range ((fullSubcategory (M₀ : SSet.{u + 1}) Q_zero).ι ≫ M₀.ι) ≤
      fullSubcategory M.total P₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact (hSubM0 v.val).1 ((mem_fullSubcategory_obj_zero Q_zero _).1 v.property)
  have hSubB1 : Subcomplex.range (fullSubcategory M.total P₀).ι ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact Or.inl ((mem_fullSubcategory_obj_zero P₀ _).1 v.property)
  have hSubB2 : Subcomplex.range (Subcomplex.lift (fullSubcategory M.total P₀).ι hSubB1) ≤
      fullSubcategory (M₀ : SSet.{u + 1}) Q_zero := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact (hSubM0 _).2 ((mem_fullSubcategory_obj_zero P₀ _).1 v.property)
  let eSubM0 : (fullSubcategory (M₀ : SSet.{u + 1}) Q_zero : SSet.{u + 1}) ≅
      (fullSubcategory M.total P₀ : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((fullSubcategory (M₀ : SSet.{u + 1}) Q_zero).ι ≫ M₀.ι) hSubF
      inv := Subcomplex.lift (Subcomplex.lift (fullSubcategory M.total P₀).ι hSubB1) hSubB2
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory _ Q_zero).ι).1
        apply (cancel_mono M₀.ι).1
        simp [Category.assoc]
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory M.total P₀).ι).1
        simp [Category.assoc] }
  have hM0_x : SSet.yonedaEquiv.symm x ≫ M₀.ι = SSet.yonedaEquiv.symm x.val := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  let overMap : simplicialOvercategory (SSet.yonedaEquiv.symm x) ⟶
      simplicialOvercategory (SSet.yonedaEquiv.symm x.val) :=
    simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) M₀.ι
      (by rw [Category.id_comp, hM0_x])
  have hOverMap_proj : overMap ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x.val) =
      simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) ≫ M₀.ι :=
    simplicialOvercategoryChange_projection _ _ _ _
  let commaToM : PointwiseKanExtension.commaLink Q_zero x ⟶
      PointwiseKanExtension.commaLink P₀ x.val :=
    pullback.lift (pullback.fst _ _ ≫ overMap) (pullback.snd _ _ ≫ eSubM0.hom) (by
      rw [Category.assoc, hOverMap_proj, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, pullback.condition, Category.assoc])
  have hRangeLink : Subcomplex.range
      (PointwiseKanExtension.linkEvaluation (fullSubcategory M.total P₀).ι
        (SSet.yonedaEquiv.symm x.val)) ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    rcases simplicialJoin_vertex_mem_range (PointwiseKanExtension.commaLink P₀ x.val) Δ[0] v with
      ⟨w, rfl⟩ | ⟨t, rfl⟩
    · have hL := ConcreteCategory.congr_hom (NatTrans.congr_app
        (PointwiseKanExtension.linkEvaluation_inl (fullSubcategory M.total P₀).ι
          (SSet.yonedaEquiv.symm x.val)) (op ⦋0⦌)) w
      change P_M0 (SSet.HomotopyCategory.mk
        ((simplicialJoinInl _ _ ≫ PointwiseKanExtension.linkEvaluation _ _).app (op ⦋0⦌) w))
      rw [hL]
      exact Or.inl ((mem_fullSubcategory_obj_zero P₀ _).1
        ((PointwiseKanExtension.linkProjection _ _).app (op ⦋0⦌) w).property)
    · have hR := ConcreteCategory.congr_hom (NatTrans.congr_app
        (PointwiseKanExtension.linkEvaluation_inr (fullSubcategory M.total P₀).ι
          (SSet.yonedaEquiv.symm x.val)) (op ⦋0⦌)) t
      change P_M0 (SSet.HomotopyCategory.mk
        ((simplicialJoinInr _ _ ≫ PointwiseKanExtension.linkEvaluation _ _).app (op ⦋0⦌) t))
      rw [hR]
      have hEq : (SSet.yonedaEquiv.symm x.val).app (op ⦋0⦌) t = x.val := by
        have ht : t = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        rw [ht, SSet.yonedaEquiv_symm_zero, SSet.const_app]
        change M.total.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x.val = x.val
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
            by ext i; exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm,
          op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hEq]
      exact (mem_fullSubcategory_obj_zero P_M0 x.val).1 x.property
  let liftedEval : simplicialJoin (PointwiseKanExtension.commaLink P₀ x.val) (Δ[0] : SSet.{u + 1}) ⟶
      (M₀ : SSet.{u + 1}) :=
    Subcomplex.lift (PointwiseKanExtension.linkEvaluation (fullSubcategory M.total P₀).ι
      (SSet.yonedaEquiv.symm x.val)) hRangeLink
  have hLiftedInr : simplicialJoinInr (PointwiseKanExtension.commaLink P₀ x.val) (Δ[0] : SSet.{u + 1}) ≫
      liftedEval = SSet.yonedaEquiv.symm x := by
    apply (cancel_mono M₀.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, PointwiseKanExtension.linkEvaluation_inr, hM0_x]
  let overInv : PointwiseKanExtension.commaLink P₀ x.val ⟶
      simplicialOvercategory (SSet.yonedaEquiv.symm x) :=
    (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x)
      (PointwiseKanExtension.commaLink P₀ x.val)).symm ⟨liftedEval, hLiftedInr⟩
  let commaFromM : PointwiseKanExtension.commaLink P₀ x.val ⟶
      PointwiseKanExtension.commaLink Q_zero x :=
    pullback.lift overInv (pullback.snd _ _ ≫ eSubM0.inv) (by
      apply (cancel_mono M₀.ι).1
      rw [Category.assoc, Category.assoc]
      have h1 : overInv ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
          simplicialJoinInl _ _ ≫ liftedEval := by
        rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      rw [← Category.assoc overInv, h1, Category.assoc, Subcomplex.lift_ι,
        PointwiseKanExtension.linkEvaluation_inl]
      have h2 : eSubM0.inv ≫ (fullSubcategory (M₀ : SSet.{u + 1}) Q_zero).ι ≫ M₀.ι =
          (fullSubcategory M.total P₀).ι := by
        simp [eSubM0]
      rw [Category.assoc, h2])
  let eComma : PointwiseKanExtension.commaLink Q_zero x ≅
      PointwiseKanExtension.commaLink P₀ x.val :=
    { hom := commaToM
      inv := commaFromM
      hom_inv_id := by
        apply pullback.hom_ext
        · apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) _).injective
          apply Subtype.ext
          apply (cancel_mono M₀.ι).1
          rw [Category.assoc, pullback.lift_fst, simplicialOvercategoryHomEquiv_naturality,
            Equiv.apply_symm_apply, Category.assoc, Subcomplex.lift_ι,
            PointwiseKanExtension.linkEvaluation_on_probe, pullback.lift_fst,
            simplicialOvercategoryHomEquiv_change]
          change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
        · simp [commaToM, commaFromM, Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x.val) _).injective
          apply Subtype.ext
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            simplicialOvercategoryHomEquiv_change, Equiv.apply_symm_apply]
          change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Subcomplex.lift_ι, Category.id_comp]
          rfl
        · simp [commaToM, commaFromM, Category.assoc] }
  refine ⟨eComma, ?_⟩
  rw [PointwiseKanExtension.linkEvaluation_on_probe]
  dsimp only [eComma, commaToM]
  rw [pullback.lift_fst, simplicialOvercategoryHomEquiv_change]
  change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isLeftKanFromZeroFiber_repSubcomplex {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    let G := (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    LeftKanExtension.IsLeftKanFromZeroFiber
      ((repSubcomplex f).ι ≫ M.projection)
      ((repSubcomplex f).ι ≫ CartesianIntervalCorrespondence.sourceCoordinate G ≫ H) := by
  intro G M
  let p := M.projection
  let M₀ := repSubcomplex f
  let P₀ := repProp₀ f
  let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ p
  let U := CartesianIntervalCorrespondence.sourceCoordinate G ≫ H
  let U₀ : (M₀ : SSet.{u + 1}) ⟶ X := M₀.ι ≫ U
  have hU_P0 := isPointwiseRelativeLeftKanExtension_repProp₀ f H hH
  apply (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p₀ U₀).2
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  obtain ⟨eComma, hEval⟩ := exists_commaLinkIso_repSubcomplex f x
  have hConeEq : simplicialJoinBifunctor.map (eComma.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      PointwiseKanExtension.inducedCommaCone P₀ U x.val =
      PointwiseKanExtension.inducedCommaCone (LeftKanExtension.zeroVertices p₀) U₀ x := by
    dsimp only [PointwiseKanExtension.inducedCommaCone, U₀]
    rw [← Category.assoc, hEval, Category.assoc]
  have : IsIso eComma.hom := eComma.isIso_hom
  rw [← hConeEq]
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eComma.hom) _).1
  have hU_P0_x := hU_P0.pointwise x.val
  rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff] at hU_P0_x

set_option backward.isDefEq.respectTransparency false in
private theorem exists_repSrcEquiv {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (f : C ⟶ C') :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let M₀ := repSubcomplex f
    let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ M.projection
    ∃ src0 : L.obj C ⟶ correspondenceFiber p₀ 0,
      categoricalEquivalences src0 ∧
      src0 ≫ pullback.fst p₀ (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ M₀.ι =
        printedYonedaEmbedding C ≫ M.sourceInclusion := by
  intro L G M M₀ p₀
  let PC := printedPresheaves C
  let jC := printedYonedaEmbedding C
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let p := M.projection
  let hCart : IsCartesianFibration p :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration p := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  have : Mono M.sourceInclusion := by
    change Mono (M.source ≫ pullback.fst _ _)
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      ⟨fun g₁ g₂ _ ↦ stdSimplex.isTerminalObj₀.hom_ext g₁ g₂⟩
    exact mono_comp _ _
  have hRangeSrc : Subcomplex.range (jC ≫ M.sourceInclusion) ≤ M₀ :=
    range_le_fullSubcategory_of_vertices _ _ (fun c ↦ Or.inl ⟨c, rfl⟩)
  have hSrc0_w : Subcomplex.lift (jC ≫ M.sourceInclusion) hRangeSrc ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    change jC ≫ (M.source ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      SSet.comp_const]
  let src0 : L.obj C ⟶ correspondenceFiber p₀ 0 :=
    pullback.lift (Subcomplex.lift (jC ≫ M.sourceInclusion) hRangeSrc)
      (stdSimplex.isTerminalObj₀.from _) hSrc0_w
  refine ⟨src0, ?_, by rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]⟩
  let FV := fullVertexImage jC
  have hRangeFV : Subcomplex.range (FV.ι ≫ M.sourceInclusion) ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨c, hc⟩ := (mem_fullSubcategory_obj_zero _ x.val).1 x.property
    exact Or.inl ⟨c, congrArg (M.sourceInclusion.app (op ⦋0⦌)) hc⟩
  let fibToPC : correspondenceFiber p₀ 0 ⟶ PC :=
    pullback.lift (pullback.fst p₀ _ ≫ M₀.ι) (pullback.snd p₀ _)
      (by rw [Category.assoc]; exact pullback.condition) ≫ inv M.source
  have hFibToPC_inc : fibToPC ≫ M.sourceInclusion = pullback.fst p₀ _ ≫ M₀.ι := by
    dsimp only [fibToPC]
    change (_ ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _ = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  have hRangeFib : Subcomplex.range fibToPC ≤ FV := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    have hpm0 : p.app (op ⦋0⦌) ((pullback.fst p₀ _).app (op ⦋0⦌) z).val = stdSimplex.obj₀Equiv.symm 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p₀) (g := SSet.const (stdSimplex.obj₀Equiv.symm 0))) (op ⦋0⦌)) z
    have hmem := (mem_fullSubcategory_obj_zero _ _).1 ((pullback.fst p₀ _).app (op ⦋0⦌) z).property
    rcases hmem with ⟨c, hc⟩ | hQ
    · refine ⟨c, ?_⟩
      have hEq : (SSet.const (jC.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u + 1}) ⟶ PC) ≫ M.sourceInclusion =
          SSet.const (fibToPC.app (op ⦋0⦌) z) ≫ M.sourceInclusion := by
        rw [SSet.const_comp, SSet.const_comp]
        have hf := ConcreteCategory.congr_hom (NatTrans.congr_app hFibToPC_inc (op ⦋0⦌)) z
        change SSet.const ((jC ≫ M.sourceInclusion).app (op ⦋0⦌) c) =
          SSet.const ((fibToPC ≫ M.sourceInclusion).app (op ⦋0⦌) z)
        rw [hc, hf]; rfl
      have hConst := (cancel_mono M.sourceInclusion).1 hEq
      have hVal : jC.app (op ⦋0⦌) c = fibToPC.app (op ⦋0⦌) z := by
        simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hConst
      exact hVal
    · exfalso
      have h01 := hpm0.symm.trans (repProp₁_proj f _ hQ)
      have h01' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h01
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01'
      exact absurd h01' (by decide)
  have hESrc_w : Subcomplex.lift (FV.ι ≫ M.sourceInclusion) hRangeFV ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    change FV.ι ≫ (M.source ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      SSet.comp_const]
  let eSrc : (FV : SSet.{u + 1}) ≅ correspondenceFiber p₀ 0 :=
    { hom := pullback.lift (Subcomplex.lift (FV.ι ≫ M.sourceInclusion) hRangeFV)
        (stdSimplex.isTerminalObj₀.from _) hESrc_w
      inv := Subcomplex.lift fibToPC hRangeFib
      hom_inv_id := by
        apply (cancel_mono FV.ι).1; apply (cancel_mono M.sourceInclusion).1
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, hFibToPC_inc,
          ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply (cancel_mono M₀.ι).1
          rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
            ← Category.assoc, Subcomplex.lift_ι, hFibToPC_inc, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hFacSrc : toFullVertexImage jC ≫ eSrc.hom = src0 := by
    apply pullback.hom_ext
    · apply (cancel_mono M₀.ι).1
      dsimp only [eSrc, src0]
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
        ← Category.assoc, toFullVertexImage_ι, pullback.lift_fst, Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hFacSrc]
  let : (FV : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : IsIso eSrc.hom := eSrc.isIso_hom
  exact categoricalEquivalences.comp_mem _ _
    ((isCategoricalEquivalence_toFullVertexImage_iff jC).2
      (printedYonedaEmbedding_isFullyFaithful C)).categoricalEquivalences
    (categoricalEquivalences.of_isIso eSrc.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_repTgtEquiv {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (f : C ⟶ C') :
    let L := SSet.uliftFunctor.{u + 1, u}
    let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
    let M := CartesianIntervalCorrespondence.correspondence G
    let M₀ := repSubcomplex f
    let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ M.projection
    ∃ tgt0 : L.obj C' ⟶ correspondenceFiber p₀ 1,
      categoricalEquivalences tgt0 ∧
      tgt0 ≫ pullback.fst p₀ (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ M₀.ι =
        printedYonedaEmbedding C' ≫ M.targetInclusion := by
  intro L G M M₀ p₀
  let PC' := printedPresheaves C'
  let jC' := printedYonedaEmbedding C'
  let : PC'.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj C').Quasicategory := (quasicategory_ulift_iff C').2 inferInstance
  let p := M.projection
  let hCart : IsCartesianFibration p :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration p := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  have : Mono M.targetInclusion := by
    change Mono (M.target ≫ pullback.fst _ _)
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      ⟨fun g₁ g₂ _ ↦ stdSimplex.isTerminalObj₀.hom_ext g₁ g₂⟩
    exact mono_comp _ _
  have hRangeTgt : Subcomplex.range (jC' ≫ M.targetInclusion) ≤ M₀ :=
    range_le_fullSubcategory_of_vertices _ _ (fun c' ↦ Or.inr ⟨c', rfl⟩)
  have hTgt0_w : Subcomplex.lift (jC' ≫ M.targetInclusion) hRangeTgt ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    change jC' ≫ (M.target ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      SSet.comp_const]
  let tgt0 : L.obj C' ⟶ correspondenceFiber p₀ 1 :=
    pullback.lift (Subcomplex.lift (jC' ≫ M.targetInclusion) hRangeTgt)
      (stdSimplex.isTerminalObj₀.from _) hTgt0_w
  refine ⟨tgt0, ?_, by rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]⟩
  let FV' := fullVertexImage jC'
  have hRangeFV' : Subcomplex.range (FV'.ι ≫ M.targetInclusion) ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨c', hc'⟩ := (mem_fullSubcategory_obj_zero _ x.val).1 x.property
    exact Or.inr ⟨c', congrArg (M.targetInclusion.app (op ⦋0⦌)) hc'⟩
  let fibToPC' : correspondenceFiber p₀ 1 ⟶ PC' :=
    pullback.lift (pullback.fst p₀ _ ≫ M₀.ι) (pullback.snd p₀ _)
      (by rw [Category.assoc]; exact pullback.condition) ≫ inv M.target
  have hFibToPC'_inc : fibToPC' ≫ M.targetInclusion = pullback.fst p₀ _ ≫ M₀.ι := by
    dsimp only [fibToPC']
    change (_ ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  have hRangeFib' : Subcomplex.range fibToPC' ≤ FV' := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    have hpm1 : p.app (op ⦋0⦌) ((pullback.fst p₀ _).app (op ⦋0⦌) z).val = stdSimplex.obj₀Equiv.symm 1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p₀) (g := SSet.const (stdSimplex.obj₀Equiv.symm 1))) (op ⦋0⦌)) z
    have hmem := (mem_fullSubcategory_obj_zero _ _).1 ((pullback.fst p₀ _).app (op ⦋0⦌) z).property
    rcases hmem with hP | ⟨c', hc'⟩
    · exfalso
      have h10 := hpm1.symm.trans (repProp₀_proj f _ hP)
      have h10' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h10
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h10'
      exact absurd h10' (by decide)
    · refine ⟨c', ?_⟩
      have hEq : (SSet.const (jC'.app (op ⦋0⦌) c') : (Δ[0] : SSet.{u + 1}) ⟶ PC') ≫ M.targetInclusion =
          SSet.const (fibToPC'.app (op ⦋0⦌) z) ≫ M.targetInclusion := by
        rw [SSet.const_comp, SSet.const_comp]
        have hf := ConcreteCategory.congr_hom (NatTrans.congr_app hFibToPC'_inc (op ⦋0⦌)) z
        change SSet.const ((jC' ≫ M.targetInclusion).app (op ⦋0⦌) c') =
          SSet.const ((fibToPC' ≫ M.targetInclusion).app (op ⦋0⦌) z)
        rw [hc', hf]; rfl
      have hConst := (cancel_mono M.targetInclusion).1 hEq
      have hVal : jC'.app (op ⦋0⦌) c' = fibToPC'.app (op ⦋0⦌) z := by
        simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hConst
      exact hVal
  have hETgt_w : Subcomplex.lift (FV'.ι ≫ M.targetInclusion) hRangeFV' ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    change FV'.ι ≫ (M.target ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      SSet.comp_const]
  let eTgt : (FV' : SSet.{u + 1}) ≅ correspondenceFiber p₀ 1 :=
    { hom := pullback.lift (Subcomplex.lift (FV'.ι ≫ M.targetInclusion) hRangeFV')
        (stdSimplex.isTerminalObj₀.from _) hETgt_w
      inv := Subcomplex.lift fibToPC' hRangeFib'
      hom_inv_id := by
        apply (cancel_mono FV'.ι).1; apply (cancel_mono M.targetInclusion).1
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, hFibToPC'_inc,
          ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply (cancel_mono M₀.ι).1
          rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
            ← Category.assoc, Subcomplex.lift_ι, hFibToPC'_inc, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hFacTgt : toFullVertexImage jC' ≫ eTgt.hom = tgt0 := by
    apply pullback.hom_ext
    · apply (cancel_mono M₀.ι).1
      dsimp only [eTgt, tgt0]
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
        ← Category.assoc, toFullVertexImage_ι, pullback.lift_fst, Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hFacTgt]
  let : (FV' : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : IsIso eTgt.hom := eTgt.isIso_hom
  exact categoricalEquivalences.comp_mem _ _
    ((isCategoricalEquivalence_toFullVertexImage_iff jC').2
      (printedYonedaEmbedding_isFullyFaithful C')).categoricalEquivalences
    (categoricalEquivalences.of_isIso eTgt.hom)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.2.6.7 (canonical form).**
Given a morphism `f : C ⟶ C'` of small quasicategories, a quasicategory `X`, and a
small-colimit-preserving functor `H : printedPresheaves C ⟶ X`, the canonical left
extension `presheafRestrictionKanExtension f H` (with target
`printedYonedaEmbedding C' ≫ G ≫ H` and comparison `(printedYonedaNaturality f).h ≫ H`,
where `G = pre(L(f.op))`) is a left Kan extension of `printedYonedaEmbedding C ≫ H` along
`ulift.map f`. -/
theorem isLeftKan_presheafRestrictionKanExtension {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    (presheafRestrictionKanExtension f H).IsLeftKan := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let G := (pre (L.map (opFunctor.map f))).app spaces.{u}
  let M := CartesianIntervalCorrespondence.correspondence G
  let M₀ := repSubcomplex f
  let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ M.projection
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence G).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj C').Quasicategory := (quasicategory_ulift_iff C').2 inferInstance
  let : (M₀ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hp₀_cocart, hp₀_cocartEdge⟩ := isCocartesianFibration_repSubcomplex f
  obtain ⟨src0, hSrc0Equiv, hSrc0Inc⟩ := exists_repSrcEquiv f
  obtain ⟨tgt0, hTgt0Equiv, hTgt0Inc⟩ := exists_repTgtEquiv f
  let M₀Corr : IntervalCorrespondence (L.obj C) (L.obj C') :=
    { total := (M₀ : SSet.{u + 1})
      projection := p₀
      source := src0
      target := tgt0
      sourceEquivalence := hSrc0Equiv
      targetEquivalence := hTgt0Equiv }
  let F₀cyl : M₀Corr.Cylinder M₀Corr.sourceInclusion (L.map f ≫ M₀Corr.targetInclusion) :=
    { hom := Subcomplex.lift (naturalityCylinder f).hom (range_naturalityCylinder_le_repSubcomplex f)
      over := by rw [Subcomplex.lift_ι_assoc, (naturalityCylinder f).over]
      atSource := by
        apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, (naturalityCylinder f).atSource, ← hSrc0Inc]
        exact (Category.assoc _ _ _).symm
      atTarget := by
        apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, (naturalityCylinder f).atTarget, ← hTgt0Inc]
        simp only [M₀Corr, IntervalCorrespondence.targetInclusion, Category.assoc]
        rfl }
  have hco₀ : ∀ c : (L.obj C) _⦋0⦌,
      IsCocartesianEdge p₀ (IntervalCorrespondence.intervalEdge c ≫ F₀cyl.hom) := by
    intro c
    apply hp₀_cocartEdge
    rw [Category.assoc, Subcomplex.lift_ι]
    exact isCocartesianEdge_naturalityCylinder f c
  obtain ⟨k₀, hk₀, hover₀, hprism₀, htarget₀⟩ :=
    M₀Corr.exists_categoricalCylinderComparison hp₀_cocart F₀cyl hco₀
  let U₀ : (M₀ : SSet.{u + 1}) ⟶ X := M₀.ι ≫ CartesianIntervalCorrespondence.sourceCoordinate G ≫ H
  have hFac : k₀ ≫ U₀ = (presheafRestrictionKanExtension f H).toCylinder := by
    apply (LeftExtensionCylinder.isPushout (L.map f)).hom_ext
    · rw [← Category.assoc, hprism₀, prismIn_presheafRestrictionKanExtension_toCylinder]
      dsimp only [U₀, F₀cyl]
      rw [Subcomplex.lift_ι_assoc, ← Category.assoc, naturalityCylinder_sourceCoordinate f]
    · rw [← Category.assoc, htarget₀, LeftExtension.targetIn_toCylinder,
        presheafRestrictionKanExtension_target]
      dsimp only [U₀, M₀Corr, IntervalCorrespondence.targetInclusion]
      have hTgt' : (tgt0 ≫ pullback.fst p₀ (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ M₀.ι =
          printedYonedaEmbedding C' ≫ M.targetInclusion := by
        rw [Category.assoc]; exact hTgt0Inc
      rw [← Category.assoc, hTgt', Category.assoc, ← Category.assoc M.targetInclusion,
        CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate G]
  exact ⟨⟨(M₀ : SSet.{u + 1}), inferInstance, p₀, k₀, hk₀, hover₀, U₀, hFac,
    isLeftKanFromZeroFiber_repSubcomplex f H hH⟩⟩

/-- **HTT Lemma 5.2.6.7 (existential form).**
Given a morphism `f : C ⟶ C'` of small quasicategories, a quasicategory `X`, and a
small-colimit-preserving functor `H : printedPresheaves C ⟶ X`, the composite
`printedYonedaEmbedding C' ≫ G ≫ H` (where `G = pre(L(f.op))`) is a left Kan extension
of `printedYonedaEmbedding C ≫ H` along `ulift.map f`. -/
theorem exists_isLeftKan_presheafRestriction_comp {C C' : SSet.{u}}
    [C.Quasicategory] [C'.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    ∃ E : LeftExtension ((SSet.uliftFunctor.{u + 1, u}).map f) (printedYonedaEmbedding C ≫ H),
      E.target = printedYonedaEmbedding C' ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u} ≫ H ∧
      E.IsLeftKan :=
  ⟨presheafRestrictionKanExtension f H, presheafRestrictionKanExtension_target f H,
    isLeftKan_presheafRestrictionKanExtension f H hH⟩

end

end HigherToposTheory
