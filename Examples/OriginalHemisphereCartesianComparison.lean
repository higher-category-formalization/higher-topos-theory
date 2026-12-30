module

import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalStrictHemisphereChartProvider
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonKanTriangle
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonKanTriangleCharts
import all HigherToposTheory.Chapter6.SpacesDescent.KanAmbientComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import all LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-! The degree-one example uses the nerve of the cyclic group of order two.
The boundary of the two-simplex has a loop whose class is detected by the
sum of its three edge labels.
-/

open CategoryTheory EnrichedCategory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories SimplicialSquareGluing
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev A := ZMod 2
private abbrev G := SingleObj (Multiplicative A)
private abbrev BG := CategoryTheory.nerve G
private abbrev K := Sphere.{0} 0
private abbrev Pt := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev point : BG _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)

private def twistWeight (a b : Fin 3) : A := if a = 0 ∧ b = 2 then 1 else 0

private theorem twistWeight_comp {n : ℕ} (s : K _⦋n⦌) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    twistWeight (s.val a) (s.val c) =
      twistWeight (s.val b) (s.val c) + twistWeight (s.val a) (s.val b) := by
  have h₁ := stdSimplex.monotone_apply s.val hab
  have h₂ := stdSimplex.monotone_apply s.val hbc
  change s.val a ≤ s.val b at h₁
  change s.val b ≤ s.val c at h₂
  generalize ha : s.val a = x at *
  generalize hb : s.val b = y at *
  generalize hc : s.val c = z at *
  have h : ¬ (x = 0 ∧ y = 1 ∧ z = 2) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply s.property
    intro j
    fin_cases j
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact ⟨c, hc⟩
  have hx : x.val ≤ y.val := h₁
  have hy : y.val ≤ z.val := h₂
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [twistWeight] at hx hy h ⊢

private def twistSimplex {n : ℕ} (s : K _⦋n⦌) : ComposableArrows G n where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd (twistWeight (s.val a) (s.val b))
  map_id a := by
    change twistWeight (s.val a) (s.val a) = 0
    simp only [twistWeight, ite_eq_right_iff]
    omega
  map_comp {a b c} f g := twistWeight_comp s (leOfHom f) (leOfHom g)

private def twist : K ⟶ BG where
  app _ := ↾twistSimplex
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    rfl

private def weight (v : I ⟶ BG) : A :=
  Multiplicative.toAdd ((SSet.yonedaEquiv v).map' 0 1)

private theorem weight_triangle (v : (Δ[2] : SSet.{0}) ⟶ BG) :
    weight (stdSimplex.δ 1 ≫ v) = weight (stdSimplex.δ 0 ≫ v) + weight (stdSimplex.δ 2 ≫ v) := by
  let v' : ComposableArrows G 2 := SSet.yonedaEquiv v
  have h (i : Fin 3) :
      (SSet.yonedaEquiv (stdSimplex.δ i ≫ v) : ComposableArrows G 1) = BG.δ i v' :=
    SSet.stdSimplex.yonedaEquiv_δ_comp v i
  dsimp only [weight]
  rw [h 1, h 0, h 2]
  exact v'.map'_comp 0 1 2

private theorem weight_square (v : I ⊗ I ⟶ BG) :
    weight (SSet.ι₀ ≫ v) + weight (leftCylinderEndpoint 1 I ≫ v) =
      weight (SSet.ι₁ ≫ v) + weight (leftCylinderEndpoint 0 I ≫ v) := by
  have h₀ := weight_triangle (triangle10 ≫ v)
  have h₁ := weight_triangle (triangle01 ≫ v)
  rw [← Category.assoc, δ₁_triangle10, ← Category.assoc, δ₀_triangle10,
    ← Category.assoc, δ₂_triangle10] at h₀
  rw [← Category.assoc, δ₁_triangle01, ← Category.assoc, δ₀_triangle01,
    ← Category.assoc, δ₂_triangle01] at h₁
  rw [add_comm, ← h₀, h₁, add_comm]

private def winding (v : K ⟶ BG) : A :=
  weight (boundary.ι 2 ≫ v) + weight (boundary.ι 0 ≫ v) - weight (boundary.ι 1 ≫ v)

private theorem winding_twist : winding twist = 1 := by
  decide

private theorem winding_const : winding (SSet.const point) = 0 := by
  decide

private theorem winding_cylinder (v : K ⊗ I ⟶ BG) :
    winding (SSet.ι₀ ≫ v) = winding (SSet.ι₁ ≫ v) := by
  have h (i : Fin 3) :
      weight (boundary.ι i ≫ SSet.ι₀ ≫ v) +
        weight ((leftCylinderEndpoint 1 I ≫ (boundary.ι i ▷ I)) ≫ v) =
      weight (boundary.ι i ≫ SSet.ι₁ ≫ v) +
        weight ((leftCylinderEndpoint 0 I ≫ (boundary.ι i ▷ I)) ≫ v) := by
    simpa only [Category.assoc, SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc] using
      weight_square ((boundary.ι i ▷ I) ≫ v)
  have h₂₀ : leftCylinderEndpoint 1 I ≫ (boundary.ι (2 : Fin 3) ▷ I) =
      leftCylinderEndpoint 0 I ≫ (boundary.ι (0 : Fin 3) ▷ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (SSet.boundary 2).ι).1
      ext n s
      rfl
    · simp [leftCylinderEndpoint]
  have h₂₁ : leftCylinderEndpoint 0 I ≫ (boundary.ι (2 : Fin 3) ▷ I) =
      leftCylinderEndpoint 0 I ≫ (boundary.ι (1 : Fin 3) ▷ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (SSet.boundary 2).ι).1
      ext n s
      rfl
    · simp [leftCylinderEndpoint]
  have h₀₁ : leftCylinderEndpoint 1 I ≫ (boundary.ι (0 : Fin 3) ▷ I) =
      leftCylinderEndpoint 1 I ≫ (boundary.ι (1 : Fin 3) ▷ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (SSet.boundary 2).ι).1
      ext n s
      rfl
    · simp [leftCylinderEndpoint]
  have h₂ := h 2
  have h₀ := h 0
  have h₁ := h 1
  rw [h₂₀, h₂₁] at h₂
  rw [h₀₁] at h₀
  simp only [winding]
  linear_combination h₂ + h₀ - h₁

private abbrev FreeLoops := (ihom K).obj BG

private def decode (v : FreeLoops _⦋0⦌) : K ⟶ BG :=
  lift (𝟙 K) (SSet.const v) ≫ (ihom.ev K).app BG

private def encode (f : K ⟶ BG) : FreeLoops _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst K Pt ≫ f))

private theorem decode_encode (f : K ⟶ BG) : decode (encode f) = f := by
  let k : K ⟶ K ⊗ Pt := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have hf : (pointClass (encode f) : Pt ⟶ _) = curry (fst K Pt ≫ f) :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  have hk : lift (𝟙 K) (SSet.const (encode f)) = k ≫ (K ◁ curry (fst K Pt ≫ f)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [k]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd]
      dsimp only [k]
      rw [lift_snd_assoc, ← hf, SSet.comp_const]
  rw [decode, hk, Category.assoc, ← uncurry_eq, uncurry_curry, lift_fst_assoc, Category.id_comp]

private theorem decode_cylinder {a b : FreeLoops _⦋0⦌} (e : Edge a b) :
    winding (decode a) = winding (decode b) := by
  let j := SSet.yonedaEquiv.symm e.edge
  let H : K ⊗ I ⟶ BG := uncurry j
  have h₀ : SSet.ι₀ ≫ (K ◁ j) = lift (𝟙 K) (SSet.const a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, lift_snd]
      have h : (SSet.stdSimplex.isTerminalObj₀.from K : K ⟶ Pt) ≫ stdSimplex.δ 1 =
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ I) := by
        rw [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← h, Category.assoc, show stdSimplex.δ (1 : Fin 2) ≫ j = _ from
        e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ (K ◁ j) = lift (𝟙 K) (SSet.const b) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd_assoc, lift_snd]
      have h : (SSet.stdSimplex.isTerminalObj₀.from K : K ⟶ Pt) ≫ stdSimplex.δ 0 =
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ I) := by
        rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← h, Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ j = _ from
        e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hl : SSet.ι₀ ≫ H = decode a := by
    change SSet.ι₀ ≫ uncurry j = decode a
    rw [uncurry_eq, ← Category.assoc, h₀, decode]
  have hr : SSet.ι₁ ≫ H = decode b := by
    change SSet.ι₁ ≫ uncurry j = decode b
    rw [uncurry_eq, ← Category.assoc, h₁, decode]
  rw [← hl, ← hr]
  exact winding_cylinder H

private def windingComponent : π₀ FreeLoops → A :=
  π₀.lift (winding ∘ decode) (fun _ _ e ↦ decode_cylinder e)

private theorem winding_separates :
    π₀.mk (encode twist) ≠ π₀.mk (encode (SSet.const point)) := by
  intro h
  have h' := congrArg windingComponent h
  change winding (decode (encode twist)) = winding (decode (encode (SSet.const point))) at h'
  rw [decode_encode, decode_encode, winding_twist, winding_const] at h'
  exact one_ne_zero h'

private def label {n : ℕ} (a : ComposableArrows G n) {x y : Fin (n + 1)} (f : x ⟶ y) :
    Multiplicative A := a.map f

private theorem label_id {n : ℕ} (a : ComposableArrows G n) (x : Fin (n + 1)) :
    label a (𝟙 x) = 1 := a.map_id x

private theorem label_comp {n : ℕ} (a : ComposableArrows G n) {x y z : Fin (n + 1)}
    (f : x ⟶ y) (g : y ⟶ z) : label a (f ≫ g) = label a g * label a f :=
  a.map_comp f g

private theorem simplex_eq {n : ℕ} {a b : ComposableArrows G n}
    (h : ∀ (x y : Fin (n + 1)) (f : x ⟶ y), label a f = label b f) : a = b := by
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim (α := G) _ _) ?_
  intro x y f
  have cast {u v u' v' : G} (hu : u = u') (hv : v' = v) (m : u' ⟶ v') :
      (show Multiplicative A from eqToHom hu ≫ m ≫ eqToHom hv) =
        (show Multiplicative A from m) := by
    subst u' v'
    simp
  exact (h x y f).trans (cast _ _ _).symm

private def addSimplex {n : ℕ} (a b : ComposableArrows G n) : ComposableArrows G n where
  obj _ := SingleObj.star _
  map f := label a f * label b f
  map_id x := by
    change label a (𝟙 x) * label b (𝟙 x) = (1 : Multiplicative A)
    rw [label_id, label_id, mul_one]
  map_comp f g := by
    change label a (f ≫ g) * label b (f ≫ g) =
      (label a g * label b g) * (label a f * label b f)
    rw [label_comp, label_comp]
    exact mul_mul_mul_comm _ _ _ _

private def addNerve : BG ⊗ BG ⟶ BG where
  app _ := ↾fun s ↦ addSimplex s.1 s.2
  naturality _ _ _ := rfl

private theorem twist_add_twist {n : ℕ} (s : K _⦋n⦌) (v : ComposableArrows G n) :
    addSimplex (twistSimplex s) (addSimplex (twistSimplex s) v) = v := by
  apply simplex_eq
  intro x y f
  have h (a : Multiplicative A) : a * a = 1 := by
    have k : ∀ x : ZMod 2, x + x = 0 := by decide
    exact k a
  change label (twistSimplex s) f * (label (twistSimplex s) f * label v f) = label v f
  rw [← mul_assoc, h, one_mul]

private def translation : FreeLoops ⟶ FreeLoops :=
  curry (lift (fst K FreeLoops ≫ twist) ((ihom.ev K).app BG) ≫ addNerve)

private theorem translation_uncurry :
    (K ◁ translation) ≫ (ihom.ev K).app BG =
      lift (fst K FreeLoops ≫ twist) ((ihom.ev K).app BG) ≫ addNerve := by
  rw [← uncurry_eq, translation, uncurry_curry]

private theorem translation_square : translation ≫ translation = 𝟙 FreeLoops := by
  apply (ihom.adjunction K).homEquiv FreeLoops BG |>.symm.injective
  change uncurry (translation ≫ translation) = uncurry (𝟙 FreeLoops)
  rw [uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc, translation_uncurry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  ext n s
  change addSimplex (twistSimplex s.1)
    ((((K ◁ translation) ≫ (ihom.ev K).app BG).app _ s)) = _
  rw [translation_uncurry]
  exact twist_add_twist _ _

private theorem translation_const :
    translation.app _ (encode (SSet.const point)) = encode twist := by
  have h : curry (fst K Pt ≫ SSet.const point) ≫ translation = curry (fst K Pt ≫ twist) := by
    apply (ihom.adjunction K).homEquiv Pt BG |>.symm.injective
    change uncurry (_ ≫ translation) = uncurry (curry (fst K Pt ≫ twist))
    rw [uncurry_eq, whiskerLeft_comp, Category.assoc, translation_uncurry, uncurry_curry]
    ext n s
    apply simplex_eq
    intro x y f
    have he : (K ◁ curry (fst K Pt ≫ SSet.const point)) ≫ (ihom.ev K).app BG =
        fst K Pt ≫ SSet.const point := by rw [← uncurry_eq, uncurry_curry]
    change label (twistSimplex s.1) f *
      label (((K ◁ curry (fst K Pt ≫ SSet.const point)) ≫ (ihom.ev K).app BG).app _ s) f =
        label (twistSimplex s.1) f
    rw [he]
    change _ * 1 = _
    exact mul_one _
  exact (SSet.yonedaEquiv_comp (curry (fst K Pt ≫ SSet.const point)) translation).symm.trans
    (congrArg SSet.yonedaEquiv h)

@[reassoc]
private theorem translation_over (b : Pt ⟶ K) :
    translation ≫ pointEvaluation b BG = pointEvaluation b BG := by
  apply uncurry_injective
  rw [uncurry_natural_left, pointEvaluation, uncurry_pre, whisker_exchange_assoc]
  change (b ▷ FreeLoops) ≫ ((K ◁ translation) ≫ (ihom.ev K).app BG) =
    (b ▷ FreeLoops) ≫ (ihom.ev K).app BG
  rw [translation_uncurry]
  ext d s
  obtain ⟨⟨n⟩⟩ := d
  apply simplex_eq
  intro x y f
  let r : K _⦋n⦌ := b.app _ s.1
  change label (twistSimplex r) f * _ = _
  have hv : b = SSet.const (SSet.yonedaEquiv b) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hs : r.val x = r.val y := by
    dsimp only [r]
    rw [hv]
    rfl
  have w : label (twistSimplex r) f = 1 := by
    change twistWeight (r.val x) (r.val y) = 0
    rw [hs]
    simp only [twistWeight, ite_eq_right_iff]
    omega
  rw [w, one_mul]
  rfl

private instance : BG.KanComplex := by
  apply kanComplex_of_quasicategory_of_invStruct
  suffices ∀ {x y : BG _⦋0⦌} (e : Edge x y), Nonempty e.InvStruct from
    fun e ↦ this (Edge.mk' e)
  intro x y e
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  refine ⟨⟨nerve.edgeMk (inv f), ?_, ?_⟩⟩
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 a)).2 (IsIso.hom_inv_id f)).some
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 b)).2 (IsIso.inv_hom_id f)).some

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev q : BG ⟶ Pt := stdSimplex.isTerminalObj₀.from BG

private instance : Fibration q :=
  (HomotopicalAlgebra.isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance

private abbrev L := strictEvaluatedSphere q 0

private abbrev ev := pointEvaluation
  (SSet.const (boundaryLastVertex 1) : Pt ⟶ K) BG ≫ pointCotensorNatIso.hom.app BG

private def loopsProjection : L.val.left ≅ FreeLoops := by
  let t := (ihom K).map q
  let c := constantFamily K Pt
  let I := IsTerminal.isTerminalObj (ihom K) Pt stdSimplex.isTerminalObj₀
  let v := (IsTerminal.isTerminalObj (ihom Pt) Pt stdSimplex.isTerminalObj₀).from FreeLoops
  let j := pullback.lift (𝟙 FreeLoops) v (I.hom_ext _ _ : 𝟙 _ ≫ t = v ≫ c)
  refine ⟨pullback.fst t c, j, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · change pullback.fst t c ≫ j ≫ pullback.fst t c = pullback.fst t c
    simp [j]
  · exact (IsTerminal.isTerminalObj (ihom Pt) Pt stdSimplex.isTerminalObj₀).hom_ext _ _

private theorem loopsProjection_ev : loopsProjection.hom ≫ ev = L.val.hom := by
  rfl

private abbrev P₀ := strictSourceProduct (𝟙 BG) q 0

private def productProjection : P₀.val.left ≅ FreeLoops := by
  let e : P₀.val.left ≅ L.val.left := asIso (pullback.fst L.val.hom (𝟙 BG))
  exact e ≪≫ loopsProjection

private theorem productProjection_ev : productProjection.hom ≫ ev = P₀.val.hom := by
  change (pullback.fst L.val.hom (𝟙 BG) ≫ loopsProjection.hom) ≫ ev = _
  rw [Category.assoc, loopsProjection_ev, pullback.condition, Category.comp_id]
  rfl

private def productTranslation : P₀.val ⟶ P₀.val := Over.homMk
  (productProjection.hom ≫ translation ≫ productProjection.inv) (by
    rw [← productProjection_ev]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [ev, translation_over_assoc])

private theorem productTranslation_sq :
    productTranslation ≫ productTranslation = 𝟙 P₀.val := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.id_left]
  change (productProjection.hom ≫ translation ≫ productProjection.inv) ≫
      (productProjection.hom ≫ translation ≫ productProjection.inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc translation, translation_square, Category.id_comp, Iso.hom_inv_id]

open BifibrantSliceNerve in
private theorem rightPoints_component_eq {Q : SSet.{v}} [Q.Quasicategory] {x y : Q _⦋0⦌}
    (a b : (Δ[0] : SSet.{v}) ⟶ HigherToposTheory.rightMappingSpace x y)
    (h : HomotopyCategory.homMk (rightPointEdge a) = HomotopyCategory.homMk (rightPointEdge b)) :
    π₀.mk (SSet.yonedaEquiv a) = π₀.mk (SSet.yonedaEquiv b) := by
  obtain ⟨T⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show HomotopyCategory.homMk (Edge.id x) ≫ HomotopyCategory.homMk (rightPointEdge b) =
      HomotopyCategory.homMk (rightPointEdge a) by rw [HomotopyCategory.homMk_id, Category.id_comp, h])
  let t := SSet.yonedaEquiv.symm T.simplex
  have hFace (i : Fin 3) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ t) = Q.δ i T.simplex := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hF (i : Fin 2) (u : (Δ[0] : SSet.{v}) ⟶ HigherToposTheory.rightMappingSpace x y)
      (hu : Q.δ i.castSucc T.simplex = (rightPointEdge u).edge) :
      stdSimplex.δ i.castSucc ≫ t = (rightMappingSpaceStdSimplexEquiv x y 0 u).val :=
    SSet.yonedaEquiv.injective ((hFace _).trans hu)
  have hf₂ : stdSimplex.δ (2 : Fin 3) ≫ t = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [hFace, T.d₂, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const, Edge.id_edge]
  have hf₀ : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (rightPointEdge b).edge :=
    SSet.yonedaEquiv.injective ((hFace _).trans (T.d₀.trans (Equiv.apply_symm_apply _ _).symm))
  have hi : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext j : 3
    fin_cases j <;> rfl
  have hj : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    rw [← stdSimplex.map_comp]
    exact congrArg stdSimplex.map (by decide)
  let τ : { m : (Δ[2] : SSet.{v}) ⟶ Q //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ m = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ m = SSet.const y } :=
    ⟨t, by rw [hi]; exact hf₂, by
      rw [hj, Category.assoc, hf₀, Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
  let E := rightMappingSpaceStdSimplexEquiv x y 1
  let j := E.symm τ
  have endpt (i : Fin 2) (u : (Δ[0] : SSet.{v}) ⟶ HigherToposTheory.rightMappingSpace x y)
      (hu : Q.δ i.castSucc T.simplex = (rightPointEdge u).edge) :
      stdSimplex.δ i ≫ j = u := by
    apply (rightMappingSpaceStdSimplexEquiv x y 0).injective
    apply Subtype.ext
    change (rightMappingSpaceStdSimplexEquiv x y 0
      (stdSimplex.map (SimplexCategory.δ i) ≫ j)).val = _
    rw [rightMappingSpaceStdSimplexEquiv_naturality, rightMappingFace]
    change stdSimplex.δ i.castSucc ≫ (E (E.symm τ)).val = _
    rw [Equiv.apply_symm_apply]
    exact hF i u hu
  exact π₀.sound (Edge.mk (SSet.yonedaEquiv j)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, endpt 1 a T.d₁])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, endpt 0 b T.d₀]))

open BifibrantSliceNerve in
private theorem point_components_eq {C : SmallSimplicialCategory.{v}}
    [localKan : ∀ a b : C, (a ⟶[SSet.{v}] b).KanComplex]
    {a b : C} (f g : ForgetEnrichment.of SSet.{v} a ⟶ ForgetEnrichment.of SSet.{v} b)
    (h : ordinaryPointHom (C := C) f = ordinaryPointHom (C := C) g) :
    π₀.mk (SSet.unitHomEquiv _ (eHomEquiv SSet.{v} f)) =
      π₀.mk (SSet.unitHomEquiv _ (eHomEquiv SSet.{v} g)) := by
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v} C) _ _ localKan
  let r := coherentHomToRightMapping a b
  have hr : Function.Injective (mapπ₀ r) :=
    (bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q r
      (Localization.inverts _ _ _ (coherentHomToRightMapping_geometric a b (localKan a b)))).1
  let k (j : ForgetEnrichment.of SSet.{v} a ⟶ ForgetEnrichment.of SSet.{v} b) :=
    pointUnitIso.hom ≫ eHomEquiv SSet.{v} j ≫ r
  have hk (j : ForgetEnrichment.of SSet.{v} a ⟶ ForgetEnrichment.of SSet.{v} b) :
      π₀.mk (SSet.yonedaEquiv (k j)) =
        mapπ₀ r (π₀.mk (SSet.unitHomEquiv _ (eHomEquiv SSet.{v} j))) := by
    dsimp only [k]
    rw [← Category.assoc, pointUnitIso_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, mapπ₀_mk]
    rfl
  have hk' (j : ForgetEnrichment.of SSet.{v} a ⟶ ForgetEnrichment.of SSet.{v} b) :
      HomotopyCategory.homMk (rightPointEdge (k j)) = ordinaryPointHom (C := C) j := by
    have hj := rightMappingComponents_point (C := C) j
    rw [rightMappingComponents, π₀.lift_mk, Equiv.symm_apply_apply] at hj
    exact hj
  have he := (hk' f).trans (h.trans (hk' g).symm)
  exact hr ((hk f).symm.trans ((rightPoints_component_eq (k f) (k g) he).trans (hk g)))

private def evaluationOnSlicePoint {X : SSet.{0}} (A B : Over X) (a : A.left _⦋0⦌) :
    sliceEnrichedMapping A B ⟶ B.left where
  app d := ↾fun m ↦ SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (stdSimplex.obj d.unop)) ≫ m.val)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro m
    change SSet.yonedaEquiv
      (lift (SSet.const a) (𝟙 (stdSimplex.obj e.unop)) ≫ A.left ◁ stdSimplex.map f.unop ≫ m.val) =
      B.left.map f (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (stdSimplex.obj d.unop)) ≫ m.val))
    refine (congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_naturality f.unop (lift (SSet.const a) (𝟙 (stdSimplex.obj d.unop)) ≫ m.val)).symm
    simp only [← Category.assoc]
    congr 1

private theorem evalAt_strictPoint {X : SSet.{0}} {A B : KanSlice X} (m : A.val ⟶ B.val)
    (a : A.val.left _⦋0⦌) :
    (evaluationOnSlicePoint A.val B.val a).app _ (SSet.unitHomEquiv _ (strictOverPoint m)) =
      m.left.app _ a := by
  change SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Pt) ≫ fst _ _ ≫ m.left) = _
  rw [lift_fst_assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem productTranslation_changesComponent :
    HomotopyCategory.homMk (strictSliceEdge (A := P₀) (B := P₀) productTranslation) ≠ 𝟙 _ := by
  intro h
  have hid : HomotopyCategory.homMk (strictSliceEdge (A := P₀) (B := P₀) (𝟙 P₀.val)) = 𝟙 _ := by
    change BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow (𝟙 P₀.val)) = _
    rw [show strictOrdinaryArrow (𝟙 P₀.val) = 𝟙 _ by
      dsimp only [strictOrdinaryArrow]
      rw [strictSmallArrow_id]
      exact (ordinaryEquiv.{0,1} (KanSlice BG)).functor.map_id _]
    exact BifibrantSliceNerve.ordinaryPointHom_id _
  have he : BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow productTranslation) =
      BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow (𝟙 P₀.val)) := h.trans hid.symm
  let : ∀ a b : lifted.{0,1} (KanSlice BG), (a ⟶[SSet.{1}] b).KanComplex := KanSliceBaseChange.liftedKan BG
  have hp := point_components_eq _ _ he
  let D := sliceEnrichedMapping P₀.val P₀.val
  change π₀.mk (X := SSet.uliftFunctor.{1,0}.obj D)
      (ULift.up (SSet.unitHomEquiv _ (strictOverPoint productTranslation))) =
    π₀.mk (ULift.up (SSet.unitHomEquiv _ (strictOverPoint (𝟙 P₀.val)))) at hp
  let a := productProjection.inv.app _ (encode (SSet.const point))
  let r := evaluationOnSlicePoint P₀.val P₀.val a ≫ productProjection.hom
  let v : π₀ (SSet.uliftFunctor.{1,0}.obj D) → π₀ FreeLoops :=
    π₀.lift (fun s ↦ π₀.mk (r.app _ s.down)) (fun b c e ↦ by
      let e' : D.Edge b.down c.down := ⟨e.edge.down, congrArg ULift.down e.src_eq,
        congrArg ULift.down e.tgt_eq⟩
      exact π₀.sound (e'.map r))
  have hh := congrArg v hp
  change π₀.mk (r.app _ (SSet.unitHomEquiv _ (strictOverPoint productTranslation))) =
    π₀.mk (r.app _ (SSet.unitHomEquiv _ (strictOverPoint (𝟙 P₀.val)))) at hh
  change π₀.mk (productProjection.hom.app _
      ((evaluationOnSlicePoint P₀.val P₀.val a).app _ (SSet.unitHomEquiv _
        (strictOverPoint productTranslation)))) =
    π₀.mk (productProjection.hom.app _
      ((evaluationOnSlicePoint P₀.val P₀.val a).app _ (SSet.unitHomEquiv _
        (strictOverPoint (𝟙 P₀.val))))) at hh
  rw [evalAt_strictPoint, evalAt_strictPoint] at hh
  have ht : productTranslation.left ≫ productProjection.hom = productProjection.hom ≫ translation := by
    change (productProjection.hom ≫ translation ≫ productProjection.inv) ≫ productProjection.hom = _
    simp [Category.assoc]
  change π₀.mk ((productTranslation.left ≫ productProjection.hom).app _ a) =
    π₀.mk ((𝟙 P₀.val.left ≫ productProjection.hom).app _ a) at hh
  rw [ht, Category.id_comp] at hh
  have ha : productProjection.hom.app _ a = encode (SSet.const point) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app productProjection.inv_hom_id (op ⦋0⦌)) _
  change π₀.mk (translation.app _ (productProjection.hom.app _ a)) =
    π₀.mk (productProjection.hom.app _ a) at hh
  rw [ha, translation_const] at hh
  exact winding_separates hh

private def productTranslationClass :
    HomotopyCategory.mk (sliceVertex P₀) ≅ HomotopyCategory.mk (sliceVertex P₀) := by
  let : IsIso productTranslation := ⟨⟨productTranslation, productTranslation_sq, productTranslation_sq⟩⟩
  let : IsIso productTranslation.left := (Over.forget BG).map_isIso productTranslation
  let : IsIso (HomotopyCategory.homMk (strictSliceEdge (A := P₀) (B := P₀) productTranslation)) :=
    strictSliceEdge_isIso_of_weakEquivalence _
  exact asIso (HomotopyCategory.homMk (strictSliceEdge (A := P₀) (B := P₀) productTranslation))

section OriginalTest

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

variable {x y z : spaces.{0} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h)
  {τ : SphereTruncation (overcategoryVertex g) 1}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
  {F : pointSlice spaces.{0} y ⟶ pointSlice spaces.{0} x}
  (CX : nerve BG ⟶ pointSlice spaces.{0} x) (CY : nerve BG ⟶ pointSlice spaces.{0} y)
  (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
  (mate : AreHomotopic (nervePullback (𝟙 BG) ≫ CX) (CY ≫ F))
  (sphere : HomotopyCategory.mk (strictChartVertex CY L) ≅
    HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
  (equator : HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator (𝟙 BG) 0)) ≅
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation)))

local notation "Q₀" => triangleBoundaryProjection σ
set_option maxHeartbeats 850000 in
private abbrev sourceTest : KanSlice BG := strictHemisphereSource (𝟙 BG) q 0

local notation "aᴮ" => strictChartVertex J' sourceTest
local notation "cᴮ" => strictChartVertex J' P₀

set_option maxHeartbeats 900000 in
private theorem conjugate_ne_id {D : Type v} [Category D] {a b : D}
    (e : a ≅ b) (d : a ≅ a) (hd : d.hom ≠ 𝟙 _) :
    (e.symm ≪≫ d ≪≫ e).hom ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun k ↦ e.hom ≫ k ≫ e.inv) h
  apply hd
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h'

set_option maxHeartbeats 1800000 in
/-- On the cyclic group example with identity first map and terminal
second target, changing the admissible native comparison can obstruct
every representative of the selected product class. Both evaluations
exist on the given chart, and the equator class stays fixed. -/
theorem degreeOneCartesianComparison_counterexample
    (hCX : categoricalEquivalences CX)
    (B : OriginalTriangleBoundary σ τ P υ F)
    (M : OriginalStrictHemisphereDiagram σ (𝟙 BG) q 0 J')
    (s : Over.mk (pointClass aᴮ) ⟶ fatHemisphereSourceInSlice (triangleEdgeInSlice σ) 0) :
    let d := strictChartVertex J' (strictEvaluatedEquator (𝟙 BG) 0)
    let hd : (Q₀).app _ d = strictChartVertex CX (strictEvaluatedEquator (𝟙 BG) 0) :=
      congrArg (fun J : nerve BG ⟶ pointSlice spaces.{0} x ↦
        strictChartVertex J (strictEvaluatedEquator (𝟙 BG) 0)) hJ'
    ∃ (B' : OriginalTriangleBoundary σ τ P υ F)
      (productEval : pointRepresentable cᴮ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
      categoricalEquivalences productEval.left ∧ categoricalEquivalences equatorEval.left ∧
      projectedRepresentedClass Q₀ productEval =
        (strictProductProjectionIso σ (𝟙 BG) q B' CX CY J' hJ' mate sphere).hom ∧
      projectedRepresentedClass Q₀ equatorEval = (eqToIso (congrArg HomotopyCategory.mk hd) ≪≫ equator).hom ∧
      ∀ m : pointRepresentable cᴮ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Q₀ m = projectedRepresentedClass Q₀ productEval →
        ¬ HasFixedSphereTransport σ (𝟙 BG) q 0 J' M.product m s := by
  dsimp only
  let E := mapHomotopyCategory CX
  let : E.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hCX
  have hChart : CX.app _ (sliceVertex P₀) = (Q₀).app _ cᴮ :=
    (congrArg (fun J : nerve BG ⟶ pointSlice spaces.{0} x ↦ J.app _ (sliceVertex P₀)) hJ').symm
  let e := eqToIso (congrArg HomotopyCategory.mk hChart) ≪≫
    strictProductProjectionIso σ (𝟙 BG) q B CX CY J' hJ' mate sphere
  let d := E.mapIso productTranslationClass
  have hd : d.hom ≠ 𝟙 _ := by
    intro h
    apply productTranslation_changesComponent
    exact E.map_injective (h.trans (E.map_id _).symm)
  have := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hProduct : categoricalEquivalences M.product.left := by
    apply representedEdge_categorical_of_isIso
    rw [M.product_edge, ← mapHomotopyCategory_map_homMk]
    infer_instance
  obtain ⟨B', hB'⟩ := exists_boundaryComparison_without_fixedSphereTransport σ (𝟙 BG) q 0
    CX CY J' hJ' mate sphere B M.product hProduct s (e.symm ≪≫ d ≪≫ e) (conjugate_ne_id e d hd)
  obtain ⟨m, n, hm, hn, hm', hn'⟩ := exists_strictProductAndEquatorEvaluation
    σ (𝟙 BG) q B' CX CY J' hJ' mate sphere equator
  have hClass : projectedRepresentedClass Q₀ m =
      (strictProductProjectionIso σ (𝟙 BG) q B' CX CY J' hJ' mate sphere).hom := by
    change HomotopyCategory.homMk ((representedEdge m).map Q₀) = _
    simpa only [mapHomotopyCategory_map_homMk] using hm'
  refine ⟨B', m, n, hm, hn, hClass, ?_, fun m' hm'' ↦ hB' m' (hm''.trans hClass)⟩
  change HomotopyCategory.homMk ((representedEdge n).map Q₀) = _
  simpa only [mapHomotopyCategory_map_homMk] using hn'

end OriginalTest

section AmbientTest

open BifibrantSliceNerve
attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

private instance : Pt.KanComplex := kanComplex_standardPoint

private instance : Fibration (𝟙 BG) :=
  (fibration_iff _).2 ((fibrations SSet.{0}).id_mem BG)

private abbrev ambientBG := KanAmbientComparison.fromKan (KanCat.of BG)
private abbrev ambientPt := KanAmbientComparison.fromKan (KanCat.of Pt)

private def ambientModelMap :
    ForgetEnrichment.of SSet.{1} ambientBG ⟶ ForgetEnrichment.of SSet.{1} ambientPt :=
  restrictMap (a := ambientBG) (b := ambientPt) ((down SSet.{0}).inverse.map q)

private theorem modelMap_terminal : modelMap ambientModelMap = q := by
  change (down SSet.{0}).functor.map
    ((DerivedQuillenAdjunction.bifibrantInclusion (liftedModelEnrichment SSet.{0})).forget.map
      (restrictMap (a := ambientBG) (b := ambientPt) ((down SSet.{0}).inverse.map q))) = q
  rw [restrictMap_ι, down_up_arrow]

private abbrev ambientFirst : Edge (ambientVertex ambientBG) (ambientVertex ambientBG) :=
  ambientEdge (𝟙 (ForgetEnrichment.of SSet.{1} ambientBG))

private abbrev ambientSecond : Edge (ambientVertex ambientBG) (ambientVertex ambientPt) :=
  ambientEdge ambientModelMap

private theorem ambientFirst_isIso : IsIso (HomotopyCategory.homMk ambientFirst) := by
  change IsIso ((mapHomotopyCategory KanAmbientComparison.ambientNerveIso.hom).map
    (ordinaryPointHom (𝟙 (ForgetEnrichment.of SSet.{1} ambientBG))))
  rw [ordinaryPointHom_id, CategoryTheory.Functor.map_id]
  infer_instance

private def ambientTriangle : Edge.CompStruct ambientFirst ambientSecond ambientSecond := by
  simpa only [Category.id_comp] using
    (ambientEdge_comp (𝟙 (ForgetEnrichment.of SSet.{1} ambientBG)) ambientModelMap).some

private theorem modelMap_identity :
    modelMap (𝟙 (ForgetEnrichment.of SSet.{1} ambientBG)) = 𝟙 BG :=
  ((DerivedQuillenAdjunction.bifibrantInclusion (liftedModelEnrichment SSet.{0})).forget ⋙
    (down SSet.{0}).functor).map_id (ForgetEnrichment.of SSet.{1} ambientBG)

private def ambientCommonTriangle : CommonKanTriangle ambientFirst ambientSecond ambientSecond := by
  let u : ForgetEnrichment.of SSet.{1} ambientBG ⟶ ForgetEnrichment.of SSet.{1} ambientBG := 𝟙 _
  have hId : modelMap u = 𝟙 BG := modelMap_identity
  have hFirst : Fibration (modelMap u) :=
    (fibration_iff _).2 (hId.symm ▸ (fibrations SSet.{0}).id_mem BG)
  have hSecond : Fibration (modelMap ambientModelMap) := modelMap_terminal.symm ▸ inferInstance
  have H : Edge.CompStruct ambientFirst ambientFirst ambientFirst := by
    simpa only [Category.id_comp, u] using (ambientEdge_comp u u).some
  have T : Edge.CompStruct ambientFirst (ambientSecond.ofEq rfl rfl) ambientSecond :=
    ambientTriangle.ofEq rfl rfl rfl
  exact ⟨ambientBG, ambientBG, ambientPt, u, ambientModelMap, hFirst, hSecond, rfl, ambientFirst,
    ambientFirst, ambientFirst_isIso, ambientFirst_isIso, ambientFirst, H, H, T,
    ⟨by simpa only [u, Category.id_comp] using T⟩⟩

private abbrev ambientBased (F : pullbackRightFunctor ambientFirst) :=
  ambientSliceChart ambientBG ≫ typedSlicePullback ambientFirst F

private abbrev ambientProjection := triangleBoundaryProjection ambientTriangle

set_option maxHeartbeats 1200000 in
private theorem ambientProductMate (F : pullbackRightFunctor ambientFirst)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F) :
    AreHomotopic (nervePullback (𝟙 BG) ≫ ambientBased F)
      (ambientBased F ≫ typedSlicePullback ambientFirst F) := by
  let p := 𝟙 (ForgetEnrichment.of SSet.{1} ambientBG)
  let : Fibration (modelMap p) := (fibration_iff _).2
    (modelMap_identity.symm ▸ (fibrations SSet.{0}).id_mem BG)
  have h := (ambientSliceChart_mate p F hF).comp_right (typedSlicePullback ambientFirst F)
  simpa only [p, modelMap_identity, ambientBased, Category.assoc] using h

private abbrev ambientTransportEndpoints
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0) : Prop :=
  let e := triangleEdgeInSlice ambientTriangle
  let a := strictChartVertex J' sourceTest
  let lower := s.left ≫ fatSourceUnbased e 0 ≫ fatSourceLower e 0
  let sphere := s.left ≫ fatSourceUnbased e 0 ≫ fatSourceSphere e 0
  lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex 0) ≫ equatorLower 0) =
    pointClass a ≫ fatBoundaryBaseMap e ∧
  (s ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫ fatTargetEquator e 0 =
    lower ≫ fatCylinderRestrict e (equatorLower 0) ∧
  (s ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫ fatTargetUpper e 0 =
    sphere ≫ sphereUp (y := overcategoryVertex ambientSecond) 0

set_option maxHeartbeats 2300000 in
private theorem ambientTransport (F : pullbackRightFunctor ambientFirst)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F)
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (hJ' : J' ≫ ambientProjection = ambientBased F) :
    ∃ s, ambientTransportEndpoints J' s := by
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let J'R : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle) := J'
  have hJ'R : J'R ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have h := R.exists_originalHemisphereFatTransport ambientTriangle 0 F hF J'R hJ'R
  dsimp only at h ⊢
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J' (strictHemisphereSource p' q' 0) = strictChartVertex J' sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex J'R (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J' sourceTest := same modelMap_identity modelMap_terminal
  rw [ha] at h
  exact h

set_option maxHeartbeats 1100000 in
private def strictEquatorIso :
    HomotopyCategory.mk (sliceVertex (strictEvaluatedEquator (𝟙 BG) 0)) ≅
      HomotopyCategory.mk (sliceVertex (fibrationObject (𝟙 BG))) := by
  let p : BG ⟶ BG := 𝟙 _
  let K₀ := Equator.{0} 0
  let b : Pt ⟶ K₀ := SSet.const (boundaryLastVertex 0)
  let A := strictEvaluatedEquator p 0
  have hEval : relativeEvaluation p b = pullback.snd ((ihom K₀).map p) (constantFamily K₀ BG) := by
    change pullback.fst _ _ ≫ pointEvaluation b BG = _
    have hp : (ihom K₀).map p = 𝟙 _ := (ihom K₀).map_id BG
    let r := pullback.fst ((ihom K₀).map p) (constantFamily K₀ BG)
    have hr : r ≫ (ihom K₀).map p = r := (congrArg (r ≫ ·) hp).trans (Category.comp_id r)
    calc
      _ = (r ≫ (ihom K₀).map p) ≫ pointEvaluation b BG :=
        congrArg (· ≫ pointEvaluation b BG) hr.symm
      _ = _ := by
        dsimp only [r]
        rw [Category.assoc, pullback.condition_assoc, constantFamily_pointEvaluation, Category.comp_id]
  let m : A.val ⟶ (fibrationObject p).val := Over.homMk A.val.hom (Category.comp_id _)
  let : IsIso m.left := by
    change IsIso (relativeEvaluation p b ≫ pointCotensorNatIso.hom.app BG)
    rw [hEval]
    infer_instance
  let : IsIso (HomotopyCategory.homMk (strictSliceEdge m)) := strictSliceEdge_isIso_of_weakEquivalence m
  exact asIso (HomotopyCategory.homMk (strictSliceEdge m))

set_option maxHeartbeats 850000 in
private def ambientEquatorTerminal (F : pullbackRightFunctor ambientFirst)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) (fibrationObject (𝟙 BG)))
    (equator : HomotopyCategory.mk (strictChartVertex (ambientBased F) (strictEvaluatedEquator (𝟙 BG) 0)) ≅
      HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))) :
    IsTerminal (HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))) := by
  have hFinal : IsFinal _ (overcategoryVertex ambientFirst) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) ambientFirst).1
        ((isTruncatedMorphism_neg_two_iff_isIso _).2 ambientFirst_isIso))
  have hHF := (isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinal)
  let term := hHF.isTerminal_homotopyCategory.some
  let iso := (eqToIso (congrArg HomotopyCategory.mk hy) ≪≫
    ((mapHomotopyCategory (ambientBased F)).mapIso strictEquatorIso).symm) ≪≫ equator
  exact term.ofIso iso

private abbrev ambientFirstObject : KanSlice BG := fibrationObject (𝟙 BG)

private abbrev ambientSecondObject : KanSlice Pt := fibrationObject q

private abbrev ambientEquatorObject : KanSlice BG := strictEvaluatedEquator (𝟙 BG) 0

private abbrev ambientTargetObject : KanSlice BG := strictHemisphereTarget (𝟙 BG) q 0

private abbrev ambientLowerEvaluation (F : pullbackRightFunctor ambientFirst) :=
  chartedConeEvaluation (𝟙 BG) (ambientBased F) 0

private abbrev ambientUpperEvaluation := chartedConeEvaluation q (ambientSliceChart ambientPt) 1

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
/-- In the degree-one fixture the actual fat restriction and the constant
upper restriction have the same class through the absolute equator. -/
theorem degreeOneProjectedLowerRestriction_eq
    (F : pullbackRightFunctor ambientFirst)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) ambientFirstObject)
    (equator : HomotopyCategory.mk (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
      HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation)))
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (n : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
      pointRepresentable (overcategoryVertex υ.evaluation))
    (hn : categoricalEquivalences n.left) :
    let e := triangleEdgeInSlice ambientTriangle
    let a := strictChartVertex J' sourceTest
    ∃ (t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0),
      categoricalEquivalences t.left ∧
      nativeJoinedLeg e 0 ≫ t = evaluatedSphereToRepresentable e 0 υ ∧
      projectedRepresentedClass ambientProjection M.inclusion ≫
          projectedRepresentedClass ambientProjection (T ≫ t) = projectedRepresentedClass ambientProjection n ∧
      projectedPointClass ambientProjection ((s ≫ fatHemisphereRestrictionInSlice e 0) ≫ t) =
        projectedPointClass ambientProjection ((chartIdentity a ≫ M.restriction ≫ T) ≫ t) := by
  let e := triangleEdgeInSlice ambientTriangle
  obtain ⟨t, ht, htEquiv⟩ := exists_fatTargetEvaluation_onJoinedCone e 0 υ
  let : IsIso (HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0)) :=
    strictTargetInclusionEdge_isIso (𝟙 BG) q 0
  have hι : IsIso (HomotopyCategory.homMk (representedEdge M.inclusion)) := by
    rw [M.inclusion_edge, ← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory J').map_isIso _
  obtain ⟨T, hT⟩ := exists_constantUpperMark_projectedClass e 0 ambientProjection υ
    M.inclusion (representedEdge_categorical_of_isIso M.inclusion hι) n hn t ht
  exact ⟨t, T, htEquiv, ht, hT, (ambientEquatorTerminal F υ hy equator).hom_ext _ _⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 750000 in
/-- Choose the bad comparison after transporting the original fat source.
The upper and lower evaluation classes use the given original chart. -/
theorem degreeOneTransport_counterexample
    (F : pullbackRightFunctor ambientFirst)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F)
    (hC : categoricalEquivalences (ambientBased F))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) ambientFirstObject)
    (hz : overcategoryVertex ambientSecond =
      chartVertex (ambientSliceChart ambientPt) ambientSecondObject)
    (hUpper : (sphereSliceProjection ambientSecond).app _
      (overcategoryVertex (ambientUpperEvaluation.ofEq rfl hz.symm)) =
        strictChartVertex (ambientBased F) L)
    (hLower : (sphereSliceProjection ambientFirst).app _
      (overcategoryVertex ((ambientLowerEvaluation F).ofEq rfl hy.symm)) =
        strictChartVertex (ambientBased F) ambientEquatorObject) :
    ∃ (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
        fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
      (B' : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
      (upper : StrictSphereConeComparison q (ambientSliceChart ambientPt) τ)
      (lower : StrictSphereConeComparison (𝟙 BG) (ambientBased F) (triangleTargetSphere ambientTriangle υ))
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (n : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let sphere := upperConeProjectionIso q 0 (ambientBased F) (ambientSliceChart ambientPt) hz upper hUpper
      let equator := equatorConeProjectionIso ambientTriangle (𝟙 BG) 0
        (ambientBased F) (ambientBased F) υ hy lower hLower
      let hd := congrArg (fun J : nerve BG ⟶ pointSlice spaces.{0} (ambientVertex ambientBG) ↦
        strictChartVertex J ambientEquatorObject) hJ'
      ambientTransportEndpoints J' s ∧
      fatLeftConeCylinder (sphereShape 0) ≫
          fatJoin.map (pointClass SSet.coherentIso.x₀ : (Δ[0] : SSet.{1}) ⟶ SSet.coherentIso.{1})
            (𝟙 _) ≫ lower.map =
        ((equatorUniverseIso 0).hom ▷ (Δ[1] : SSet.{1})) ≫
          suppliedSphereCylinder υ ≫ sphereSliceProjection ambientSecond ∧
      categoricalEquivalences m.left ∧ categoricalEquivalences n.left ∧
      projectedRepresentedClass ambientProjection m =
        (strictProductProjectionIso ambientTriangle (𝟙 BG) q B' (ambientBased F) (ambientBased F)
          J' hJ' (ambientProductMate F hF) sphere).hom ∧
      projectedRepresentedClass ambientProjection n =
        (eqToIso (congrArg HomotopyCategory.mk hd) ≪≫ equator).hom ∧
      ∀ m' : pointRepresentable (strictChartVertex J' P₀) ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass ambientProjection m' = projectedRepresentedClass ambientProjection m →
        ¬ HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m' s := by
  obtain ⟨s, hs⟩ := ambientTransport F hF J' hJ'
  obtain ⟨upper, lower, hl⟩ := exists_originalSphereConeComparisons ambientTriangle (𝟙 BG) q
    (ambientBased F) (ambientSliceChart ambientPt) hC (ambientSliceChart_equivalence ambientPt) hy hz τ υ
  let sphere := upperConeProjectionIso q 0 (ambientBased F) (ambientSliceChart ambientPt) hz upper hUpper
  let equator := equatorConeProjectionIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) (ambientBased F) υ hy lower hLower
  obtain ⟨B', m, n, hex, hey, hm, hn, hB'⟩ := degreeOneCartesianComparison_counterexample
    ambientTriangle (ambientBased F) (ambientBased F) J' hJ' (ambientProductMate F hF) sphere equator hC B M s
  refine ⟨s, B', upper, lower, m, n, ?_⟩
  dsimp only
  exact ⟨hs, hl, hex, hey, hm, hn, hB'⟩

end AmbientTest

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
