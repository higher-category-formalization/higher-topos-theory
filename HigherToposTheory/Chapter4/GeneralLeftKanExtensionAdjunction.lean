module

public import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
public import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointedMappingFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor

/-!
# The left Kan extension adjunction for a simplicial map

[HTT Proposition 4.3.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=306),
April 2017, printed p. 288. A supplied simplicial section on the inner anodyne
replacement gives a whole family on the time-one cylinder. Its restriction to
the time-one copy of the target is left adjoint to restriction along the
original map.

The zero-fiber comparison and the restriction from the replacement induce
trivial Kan fibrations of diagram spaces. We use these to carry the actual
family through the pointwise adjunction of Proposition 4.3.2.17. For the
second adjunction, time-one restriction is a pullback of arrow target
evaluation. The literal cylinder deformation induces the fiberwise
contraction on diagrams. The strict arrow-fiber comparison identifies each
chosen final vertex with the identity in a point overcategory, so the dual
of Proposition 5.2.4.3 applies to the specified section.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

/-! ## The literal time-one cylinder and its retraction -/

namespace HigherToposTheory.LeftExtensionCylinder

noncomputable section

variable {A B : SSet.{u}} (δ : A ⟶ B)

def retraction : LeftExtensionCylinder δ ⟶ B :=
  (isPushout δ).desc (fst A Δ[1] ≫ δ) (𝟙 B) (by simp)

@[simp, reassoc]
theorem prismIn_retraction : prismIn δ ≫ retraction δ = fst A Δ[1] ≫ δ :=
  (isPushout δ).inl_desc _ _ _

@[simp, reassoc]
theorem targetIn_retraction : targetIn δ ≫ retraction δ = 𝟙 B :=
  (isPushout δ).inr_desc _ _ _

@[simp, reassoc]
theorem sourceIn_retraction : sourceIn δ ≫ retraction δ = δ := by
  simp [sourceIn]

private def maxInterval : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun j ↦ max (x.1.down.toOrderHom j) (x.2.down.toOrderHom j), fun _ _ h ↦
      max_le_max (x.1.down.toOrderHom.monotone h) (x.2.down.toOrderHom.monotone h)⟩)
  naturality {_ _} _ := rfl

private def prismContraction (A : SSet.{u}) :
    (A ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A ⊗ Δ[1] :=
  (α_ A Δ[1] Δ[1]).hom ≫ A ◁ maxInterval

private theorem prismContraction_whisker_ι₁ :
    (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ▷ (Δ[1] : SSet.{u}) ≫ prismContraction A =
      fst A Δ[1] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · ext ⟨⟨n⟩⟩ ⟨a, t⟩ i
    change (max 1 (t i)).val = (1 : Fin 2).val
    exact congrArg Fin.val (max_eq_left (Fin.le_last _))

@[reassoc]
private theorem prismContraction_ι₀ :
    SSet.ι₀ ≫ prismContraction A = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · ext ⟨⟨n⟩⟩ ⟨a, t⟩ i
    change (max (t i) 0).val = (t i).val
    exact congrArg Fin.val (max_eq_left (Fin.zero_le _))

@[reassoc]
private theorem prismContraction_ι₁ :
    SSet.ι₁ ≫ prismContraction A = fst A Δ[1] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · ext ⟨⟨n⟩⟩ ⟨a, t⟩ i
    change (max (t i) 1).val = (1 : Fin 2).val
    exact congrArg Fin.val (max_eq_right (Fin.le_last _))

@[reassoc]
private theorem prismContraction_fst :
    prismContraction A ≫ fst A Δ[1] = fst (A ⊗ Δ[1]) Δ[1] ≫ fst A Δ[1] := rfl

private theorem prismPushout :
    IsPushout (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) (δ ▷ (Δ[1] : SSet.{u}))
      (prismIn δ ▷ (Δ[1] : SSet.{u})) (targetIn δ ▷ (Δ[1] : SSet.{u})) :=
  (isPushout δ).map (tensorRight (Δ[1] : SSet.{u}))

def contraction : LeftExtensionCylinder δ ⊗ Δ[1] ⟶ LeftExtensionCylinder δ :=
  (prismPushout δ).desc (prismContraction A ≫ prismIn δ) (fst B Δ[1] ≫ targetIn δ) (by
    rw [← Category.assoc, prismContraction_whisker_ι₁, Category.assoc, timeOne_prismIn,
      whiskerRight_fst_assoc])

@[simp, reassoc]
private theorem prismIn_contraction :
    (prismIn δ ▷ (Δ[1] : SSet.{u})) ≫ contraction δ = prismContraction A ≫ prismIn δ :=
  (prismPushout δ).inl_desc _ _ _

@[simp, reassoc]
theorem targetIn_contraction :
    (targetIn δ ▷ (Δ[1] : SSet.{u})) ≫ contraction δ = fst B Δ[1] ≫ targetIn δ :=
  (prismPushout δ).inr_desc _ _ _

theorem contraction_ι₀ : SSet.ι₀ ≫ contraction δ = 𝟙 _ := by
  apply (isPushout δ).hom_ext
  · rw [← SSet.ι₀_comp_assoc, prismIn_contraction, prismContraction_ι₀_assoc, Category.comp_id]
  · rw [← SSet.ι₀_comp_assoc, targetIn_contraction, SSet.ι₀_fst_assoc,
      Category.comp_id]

theorem contraction_ι₁ : SSet.ι₁ ≫ contraction δ = retraction δ ≫ targetIn δ := by
  apply (isPushout δ).hom_ext
  · rw [← SSet.ι₁_comp_assoc, prismIn_contraction, prismContraction_ι₁_assoc,
      timeOne_prismIn, prismIn_retraction_assoc]
  · rw [← SSet.ι₁_comp_assoc, targetIn_contraction, SSet.ι₁_fst_assoc,
      targetIn_retraction_assoc]

@[reassoc]
theorem contraction_retraction :
    contraction δ ≫ retraction δ = fst (LeftExtensionCylinder δ) Δ[1] ≫ retraction δ := by
  apply (prismPushout δ).hom_ext
  · rw [prismIn_contraction_assoc, prismIn_retraction, prismContraction_fst_assoc,
      whiskerRight_fst_assoc, prismIn_retraction]
  · rw [targetIn_contraction_assoc, whiskerRight_fst_assoc]

end

end HigherToposTheory.LeftExtensionCylinder

/-! ## Contraction of the diagram simplicial set -/

namespace HigherToposTheory.LeftExtensionCylinder

noncomputable section

variable {A B : SSet.{u}} (δ : A ⟶ B) (D : SSet.{u})

private abbrev shuffle (T E : SSet.{u}) :
    T ⊗ (E ⊗ Δ[1]) ⟶ (T ⊗ Δ[1]) ⊗ E :=
  (T ◁ (β_ E (Δ[1] : SSet.{u})).hom) ≫ (α_ T (Δ[1] : SSet.{u}) E).inv

/-- Precomposition with the cylinder contraction acts on the entire diagram
simplicial set. -/
def diagramContraction :
    (ihom (LeftExtensionCylinder δ)).obj D ⊗ Δ[1] ⟶ (ihom (LeftExtensionCylinder δ)).obj D :=
  curry (shuffle _ _ ≫ (contraction δ ▷ _) ≫ (ihom.ev _).app D)

theorem diagramContraction_ι₀ :
    SSet.ι₀ ≫ diagramContraction δ D = 𝟙 _ := by
  let M := LeftExtensionCylinder δ
  let E := (ihom M).obj D
  have h : (M ◁ SSet.ι₀) ≫ shuffle M E =
      (SSet.ι₀ : M ⟶ M ⊗ Δ[1]) ▷ E := rfl
  apply uncurry_injective
  rw [diagramContraction, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    ← Category.assoc, h, ← comp_whiskerRight, contraction_ι₀, id_whiskerRight, Category.id_comp,
    uncurry_eq, whiskerLeft_id, Category.id_comp]

theorem diagramContraction_ι₁ :
    SSet.ι₁ ≫ diagramContraction δ D = (pre (targetIn δ)).app D ≫ (pre (retraction δ)).app D := by
  let M := LeftExtensionCylinder δ
  let E := (ihom M).obj D
  have h : (M ◁ SSet.ι₁) ≫ shuffle M E =
      (SSet.ι₁ : M ⟶ M ⊗ Δ[1]) ▷ E := rfl
  apply uncurry_injective
  rw [diagramContraction, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    ← Category.assoc, h, ← comp_whiskerRight, contraction_ι₁, ← NatTrans.comp_app,
    ← pre_map, ← Category.id_comp ((pre (retraction δ ≫ targetIn δ)).app D),
    uncurry_pre_app, uncurry_eq, whiskerLeft_id, Category.id_comp]

/-- The contraction leaves the prescribed time-one diagram fixed. -/
theorem diagramContraction_over :
    diagramContraction δ D ≫ (pre (targetIn δ)).app D =
      fst ((ihom (LeftExtensionCylinder δ)).obj D) Δ[1] ≫ (pre (targetIn δ)).app D := by
  let M := LeftExtensionCylinder δ
  let E := (ihom M).obj D
  have h : (targetIn δ ▷ (E ⊗ Δ[1])) ≫ shuffle M E =
      shuffle B E ≫ ((targetIn δ ▷ (Δ[1] : SSet.{u})) ▷ E) := rfl
  have h' : shuffle B E ≫ (fst B Δ[1] ▷ E) = B ◁ fst E Δ[1] := rfl
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_pre_app, diagramContraction, uncurry_curry, ← Category.assoc,
    ← Category.assoc, h]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, targetIn_contraction, comp_whiskerRight]
  calc
    _ = (B ◁ fst E Δ[1]) ≫ (targetIn δ ▷ E) ≫ (ihom.ev M).app D := by
      simpa only [Category.assoc] using
        (congrArg (fun f : B ⊗ (E ⊗ Δ[1]) ⟶ B ⊗ E ↦
          f ≫ (targetIn δ ▷ E) ≫ (ihom.ev M).app D) h')
    _ = _ := by
      rw [uncurry_eq]
      rfl

end

end HigherToposTheory.LeftExtensionCylinder

/-! ## Comparison at time zero -/

namespace HigherToposTheory.LeftKanExtension

noncomputable section

variable {A B : SSet.{u}}

open LeftExtensionCylinder

theorem isPullback_cylinder_source (δ : A ⟶ B) :
    IsPullback (LeftExtensionCylinder.sourceIn δ) (stdSimplex.isTerminalObj₀.from A)
      (LeftExtensionCylinder.projection δ) zeroEndpoint := by
  classical
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨⟨n⟩⟩
  let d := op ⦋n⦌
  let po := (LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)
  change IsPullback ((sourceIn δ).app d) ((stdSimplex.isTerminalObj₀.from A).app d)
    ((projection δ).app d) (zeroEndpoint.app d)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · have h : sourceIn δ ≫ projection δ = stdSimplex.isTerminalObj₀.from A ≫ zeroEndpoint := by
      rw [sourceIn_projection, SSet.comp_const]
    exact NatTrans.congr_app h d
  · intro a b hab
    let project : (A ⊗ (Δ[1] : SSet.{u})).obj d ⟶ Option (A.obj d) :=
      ↾fun x ↦ if x.2 0 = 0 then some x.1 else none
    let empty : B.obj d ⟶ Option (A.obj d) := ↾fun _ ↦ none
    have hw : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]).app d ≫ project = δ.app d ≫ empty := by
      apply ConcreteCategory.hom_ext
      intro x
      change (if (1 : Fin 2) = 0 then some x else none) = none
      simp
    let e := po.desc project empty hw
    have lift_a (x : A.obj d) : e ((sourceIn δ).app d x) = some x := by
      have h := ConcreteCategory.congr_hom (po.inl_desc project empty hw) ((SSet.ι₀ : A ⟶ A ⊗ Δ[1]).app d x)
      change e ((sourceIn δ).app d x) = (if (0 : Fin 2) = 0 then some x else none) at h
      simpa using h
    simpa only [lift_a, Option.some.injEq] using congrArg (fun x ↦ e x) hab.1
  · intro x z hx
    rcases Types.eq_or_eq_of_isPushout po x with ⟨⟨a, t⟩, rfl⟩ | ⟨b, rfl⟩
    · have h : (projection δ).app d ((prismIn δ).app d (a, t)) = t :=
        congrArg (fun f : A ⊗ Δ[1] ⟶ Δ[1] ↦ f.app d
          (show (A ⊗ (Δ[1] : SSet.{u})).obj d from (a, t))) (prismIn_projection δ)
      have ht : t = (zeroEndpoint.app d) z := h.symm.trans hx
      refine ⟨a, ?_, ?_⟩
      · change (prismIn δ).app d (SSet.ι₀.app d a) = (prismIn δ).app d (a, t)
        congr 1
        change (a, (SSet.ι₀.app d a).2) = (a, t)
        refine Prod.ext ?_ ?_
        · rfl
        · rw [ht]
          rfl
      · apply stdSimplex.ext
        intro k
        exact Subsingleton.elim (α := Fin 1) _ _
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (targetIn_projection δ) d) b
      have heq := congrArg (fun v : (Δ[1] : SSet.{u}).obj d ↦ v 0) (h.symm.trans hx)
      exact False.elim ((by decide : (1 : Fin 2) ≠ 0) heq)

private theorem isIso_zeroFiberInclusion_of_const {X : SSet.{u}} (p : X ⟶ Δ[1])
    (hp : p = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    IsIso (zeroFiberInclusion p) := by
  let t := stdSimplex.isTerminalObj₀.from X
  have h : p = t ≫ zeroEndpoint := by rw [hp, SSet.comp_const]
  let q : X ⟶ zeroFiber p := pullback.lift (𝟙 X) t (by rw [Category.id_comp, h])
  refine ⟨q, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · simp [q]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem zeroFiberMap_innerHorn (n : ℕ) (k : Fin (n + 3))
    (hk : 0 < k) (hn : k < Fin.last (n + 2)) (b : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]) :
    innerAnodyneExtensions ((Over.pullback zeroEndpoint.{u}).map
      (Over.homMk (horn (n + 2) k).ι :
        Over.mk ((horn (n + 2) k).ι ≫ b) ⟶ Over.mk b)).left := by
  let j := (horn (n + 2) k).ι
  let f : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
  let r : zeroFiber (j ≫ b) ⟶ zeroFiber b := ((Over.pullback zeroEndpoint.{u}).map f).left
  have hr : r ≫ zeroFiberInclusion b = zeroFiberInclusion (j ≫ b) ≫ j := by
    simp [r, f, Over.pullback_map_left]
  change innerAnodyneExtensions r
  let β := SSet.yonedaEquiv b
  by_cases hβ : (stdSimplex.objEquiv β).toOrderHom (Fin.last (n + 2)) = 0
  · have hb : b = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      change (stdSimplex.objEquiv β).toOrderHom i = 0
      exact le_antisymm (hβ ▸ (stdSimplex.objEquiv β).toOrderHom.monotone (Fin.le_last i)) (Fin.zero_le _)
    let : IsIso (zeroFiberInclusion b) := isIso_zeroFiberInclusion_of_const b hb
    let : IsIso (zeroFiberInclusion (j ≫ b)) :=
      isIso_zeroFiberInclusion_of_const _ (by rw [hb, SSet.comp_const])
    have h := congrArg (· ≫ inv (zeroFiberInclusion b)) hr
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
    rw [h]
    exact innerAnodyneExtensions.comp_mem _ _
      (innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
        (innerAnodyneExtensions.horn_ι hk hn)) (innerAnodyneExtensions.of_isIso _)
  · have hl : Subcomplex.range (zeroFiberInclusion b) ≤ horn (n + 2) k := by
      rintro ⟨⟨d⟩⟩ x hx
      apply face_le_horn (Fin.last (n + 2)) k (Ne.symm hn.ne) (op ⦋d⦌)
      rw [stdSimplex.mem_face_iff]
      obtain ⟨a, rfl⟩ := hx
      intro i
      refine Finset.mem_compl.2 (Finset.notMem_singleton.2 (fun hi ↦ hβ ?_))
      have h := NatTrans.congr_app (pullback.condition (f := b) (g := zeroEndpoint.{u})) (op ⦋d⦌)
      have h' := ConcreteCategory.congr_hom h a
      change b.app (op ⦋d⦌) ((zeroFiberInclusion b).app (op ⦋d⦌) a) = _ at h'
      generalize (zeroFiberInclusion b).app (op ⦋d⦌) a = v at h' hi
      have he : (stdSimplex.objEquiv (b.app (op ⦋d⦌) v)).toOrderHom i = 0 :=
        congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom i) h'
      rw [show b = SSet.yonedaEquiv.symm β from (SSet.yonedaEquiv.symm_apply_apply b).symm,
        SSet.yonedaEquiv_symm_app] at he
      change (stdSimplex.objEquiv β).toOrderHom
        ((stdSimplex.objEquiv v).toOrderHom i) = 0 at he
      change (stdSimplex.objEquiv β).toOrderHom (v i) = 0 at he
      rwa [hi] at he
    let g := Subcomplex.lift (zeroFiberInclusion b) hl
    have hg : g ≫ j = zeroFiberInclusion b := Subcomplex.lift_ι _ _
    let s := pullback.lift g (pullback.snd b zeroEndpoint)
      (by rw [← Category.assoc, hg, pullback.condition])
    have hrs : r ≫ s = 𝟙 _ := by
      apply pullback.hom_ext
      · apply (cancel_mono j).1
        change (r ≫ s) ≫ zeroFiberInclusion (j ≫ b) ≫ j =
          (𝟙 _ ≫ zeroFiberInclusion (j ≫ b)) ≫ j
        rw [Category.assoc, ← Category.assoc s, show s ≫ zeroFiberInclusion (j ≫ b) = g from
          pullback.lift_fst _ _ _, hg, hr, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hsr : s ≫ r = 𝟙 _ := by
      apply pullback.hom_ext
      · change (s ≫ r) ≫ zeroFiberInclusion b = _
        rw [Category.assoc, hr, ← Category.assoc,
          show s ≫ zeroFiberInclusion (j ≫ b) = g from pullback.lift_fst _ _ _, hg, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let : IsIso r := ⟨s, hrs, hsr⟩
    exact innerAnodyneExtensions.of_isIso _

theorem zeroFiberMap_innerAnodyne {X Y : SSet.{u}} (p : X ⟶ Δ[1]) (q : Y ⟶ Δ[1])
    (f : X ⟶ Y) (hf : innerAnodyneExtensions f) (h : f ≫ q = p) :
    innerAnodyneExtensions ((Over.pullback zeroEndpoint.{u}).map
      (Over.homMk f h : Over.mk p ⟶ Over.mk q)).left := by
  rw [innerAnodyneExtensions_eq_llp_rlp] at hf ⊢
  let m : Over.mk p ⟶ Over.mk q := Over.homMk f h
  refine ((slicePullback_llp_iff_generators zeroEndpoint.{u} innerHornInclusions
    innerHornInclusions.rlp).2 ?_) m hf
  intro U V j hj b
  obtain @⟨n, k, hk, hn⟩ := hj
  rw [← innerAnodyneExtensions_eq_llp_rlp]
  exact zeroFiberMap_innerHorn n k hk hn b

end

end HigherToposTheory.LeftKanExtension

/-! ## Time-one restriction as a pullback of arrow evaluation -/

namespace HigherToposTheory.LeftExtensionCylinder

noncomputable section

variable {A B D T : SSet.{u}} (δ : A ⟶ B)

private def transposePrism :
    ((A ⊗ (Δ[1] : SSet.{u})) ⊗ T ⟶ D) ≃
      (T ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom A).obj D)) where
  toFun f := curry (curry ((α_ A Δ[1] T).inv ≫ f))
  invFun f := (α_ A Δ[1] T).hom ≫ uncurry (uncurry f)
  left_inv f := by dsimp; rw [uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]
  right_inv f := by dsimp; rw [Iso.inv_hom_id_assoc, curry_uncurry, curry_uncurry]

private theorem transposePrism_natural {U : SSet.{u}} (f : U ⟶ T)
    (g : (A ⊗ (Δ[1] : SSet.{u})) ⊗ T ⟶ D) :
    transposePrism ((A ⊗ (Δ[1] : SSet.{u})) ◁ f ≫ g) = f ≫ transposePrism g := by
  change curry (curry ((α_ A Δ[1] U).inv ≫ _ ≫ g)) = _
  rw [← Category.assoc, ← associator_inv_naturality_right, Category.assoc,
    curry_natural_left, curry_natural_left]
  rfl

private theorem transposePrism_endpoint (g : (A ⊗ (Δ[1] : SSet.{u})) ⊗ T ⟶ D) :
    transposePrism g ≫ arrowEndpoint ((ihom A).obj D) 1 =
      curry ((SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ▷ T ≫ g) := by
  change curry (curry ((α_ A Δ[1] T).inv ≫ g)) ≫ arrowEndpoint _ 1 = _
  rw [curry_arrowEndpoint, ← curry_natural_left, ← Category.assoc]
  congr 2

/-- The arrow in the source diagram quasicategory obtained by restricting to
the actual prism. -/
def diagramArrow (D : SSet.{u}) :
    (ihom (LeftExtensionCylinder δ)).obj D ⟶
      (ihom (Δ[1] : SSet.{u})).obj ((ihom A).obj D) :=
  transposePrism (uncurry ((pre (prismIn δ)).app D))

private theorem diagramArrow_comp (f : T ⟶ (ihom (LeftExtensionCylinder δ)).obj D) :
    f ≫ diagramArrow δ D = transposePrism (uncurry (f ≫ (pre (prismIn δ)).app D)) := by
  rw [diagramArrow, ← transposePrism_natural, uncurry_natural_left]

theorem diagramArrow_endpoint (D : SSet.{u}) :
    diagramArrow δ D ≫ arrowEndpoint ((ihom A).obj D) 1 =
      (pre (targetIn δ)).app D ≫ (pre δ).app D := by
  rw [diagramArrow, transposePrism_endpoint, ← curry_pre_app, curry_uncurry,
    ← NatTrans.comp_app, ← pre_map, timeOne_prismIn, pre_map, NatTrans.comp_app]

/-- Diagrams on the cylinder are exactly arrows whose target is the restriction
of the diagram prescribed on the target shape. -/
theorem isPullback_diagramArrow (D : SSet.{u}) :
    IsPullback (diagramArrow δ D) ((pre (targetIn δ)).app D)
      (arrowEndpoint ((ihom A).obj D) 1) ((pre δ).app D) := by
  refine ⟨⟨diagramArrow_endpoint δ D⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_
  · let t := transposePrism.symm s.fst
    let h : ((SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ▷ s.pt) ≫ t = (δ ▷ s.pt) ≫ uncurry s.snd := by
      apply (ihom.adjunction A).homEquiv _ _ |>.injective
      change curry _ = curry _
      rw [← transposePrism_endpoint, Equiv.apply_symm_apply]
      rw [← uncurry_pre_app, curry_uncurry]
      exact s.condition
    exact curry (((isPushout δ).map (tensorRight s.pt)).desc t (uncurry s.snd) h)
  · intro s
    rw [diagramArrow_comp, uncurry_pre_app, uncurry_curry]
    rw [IsPushout.inl_desc, Equiv.apply_symm_apply]
  · intro s
    rw [curry_pre_app, IsPushout.inr_desc, curry_uncurry]
  · intro s m hl hr
    apply (ihom.adjunction (LeftExtensionCylinder δ)).homEquiv _ _ |>.symm.injective
    change uncurry m = uncurry _
    rw [uncurry_curry]
    apply ((isPushout δ).map (tensorRight s.pt)).hom_ext
    · rw [IsPushout.inl_desc]
      change (prismIn δ ▷ s.pt) ≫ uncurry m = _
      rw [← uncurry_pre_app]
      apply (transposePrism (A := A) (D := D) (T := s.pt)).injective
      rw [Equiv.apply_symm_apply, ← diagramArrow_comp]
      exact hl
    · rw [IsPushout.inr_desc]
      change (targetIn δ ▷ s.pt) ≫ uncurry m = _
      rw [← uncurry_pre_app]
      exact congrArg uncurry hr

private theorem isCartesianFibration_op_arrowEndpoint {X : SSet.{u}} [X.Quasicategory] :
    HigherToposTheory.IsCartesianFibration (opFunctor.map (arrowEndpoint X 1)) := by
  let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h := IsBifibration.isCartesianFibration_snd ((isBifibration_iff_bifibrationOp
    (lift (arrowEndpoint X 1) (arrowEndpoint X 0))).1 (isBifibration_arrowEndpoint X))
  rw [bifibrationOp_snd, lift_fst] at h
  exact h

theorem isCocartesianFibration_targetRestriction (D : SSet.{u}) [D.Quasicategory] :
    HigherToposTheory.IsCocartesianFibration ((pre (targetIn δ)).app D) := by
  let : ((ihom A).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact isCartesianFibration_of_isPullback
    ((isPullback_diagramArrow δ D).map opFunctor) isCartesianFibration_op_arrowEndpoint

end

end HigherToposTheory.LeftExtensionCylinder

/-! ## Transport of adjunctions and the dual fiber criterion -/

namespace HigherToposTheory

noncomputable section

private theorem intervalFace_whisker {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (f ▷ Δ[1]) =
      f ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem intervalEdge_whisker {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (f ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Transport an adjunction through isomorphisms of its two endpoints. -/
theorem IsQuasicategoryLeftAdjoint.of_endpointIso
    {X Y X' Y' : SSet.{u}} [X'.Quasicategory] [Y'.Quasicategory]
    {f : X ⟶ Y} {g : Y ⟶ X} {f' : X' ⟶ Y'} {g' : Y' ⟶ X'}
    (h : IsQuasicategoryLeftAdjoint f g)
    (a : X' ≅ X) (b : Y' ≅ Y)
    (hf : a.hom ≫ f = f' ≫ b.hom) (hg : b.hom ≫ g = g' ≫ a.hom) :
    IsQuasicategoryLeftAdjoint f' g' := by
  obtain ⟨M, ⟨F, hF⟩, ⟨G, hG⟩⟩ := h
  let N : QuasicategoryAdjunction X' Y' := {
    total := M.total
    projection := M.projection
    source := a.hom ≫ M.source
    target := b.hom ≫ M.target
    sourceEquivalence := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) M.sourceEquivalence
    targetEquivalence := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) M.targetEquivalence
    sourceQuasicategory := inferInstance
    targetQuasicategory := inferInstance
    cartesian := M.cartesian
    cocartesian := M.cocartesian }
  have hSource : N.sourceInclusion = a.hom ≫ M.sourceInclusion := Category.assoc _ _ _
  have hTarget : N.targetInclusion = b.hom ≫ M.targetInclusion := Category.assoc _ _ _
  refine ⟨N, ⟨⟨(a.hom ▷ Δ[1]) ≫ F.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩,
    ⟨⟨(b.hom ▷ Δ[1]) ≫ G.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩⟩
  · change (a.hom ▷ Δ[1]) ≫ F.hom ≫ M.projection = _
    rw [F.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, F.atSource, hSource]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, F.atTarget, hTarget,
      ← Category.assoc, hf, Category.assoc]
  · rw [← Category.assoc, intervalEdge_whisker]
    exact hF _
  · change (b.hom ▷ Δ[1]) ≫ G.hom ≫ M.projection = _
    rw [G.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atSource, hSource,
      ← Category.assoc, hg, Category.assoc]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atTarget, hTarget]
  · rw [← Category.assoc, intervalEdge_whisker]
    exact hG _

theorem isQuasicategoryLeftAdjoint_of_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} {g : Y ⟶ X}
    (h : IsQuasicategoryLeftAdjoint (opFunctor.map g) (opFunctor.map f)) :
    IsQuasicategoryLeftAdjoint f g :=
  h.op.of_endpointIso (opFunctorCompOpFunctorIso.app X).symm
    (opFunctorCompOpFunctorIso.app Y).symm
    (opFunctorCompOpFunctorIso.inv.naturality f).symm
    (opFunctorCompOpFunctorIso.inv.naturality g).symm

/-- The dual of HTT Proposition 5.2.4.3, on the given coCartesian fibration and section. -/
theorem isQuasicategoryLeftAdjoint_of_fiberFinalSection {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : HigherToposTheory.IsCocartesianFibration p) (s : S ⟶ X)
    (hs : s ≫ p = 𝟙 S)
    (hFinal : ∀ (x : S _⦋0⦌) (hx : p.app (op ⦋0⦌) (s.app (op ⦋0⦌) x) = x),
      IsFinal (pullback p (SSet.const x : Δ[0] ⟶ S))
        (strictFiberVertex p (s.app (op ⦋0⦌) x) hx)) :
    IsQuasicategoryLeftAdjoint p s := by
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : InnerFibration (opFunctor.map p) := hp.innerFibration
  let : X.op.Quasicategory := quasicategory_of_innerFibration (opFunctor.map p)
  let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared p).1 hp).1⟩
  let : X.Quasicategory := quasicategory_of_innerFibration p
  apply isQuasicategoryLeftAdjoint_of_op
  have hs' : opFunctor.map s ≫ opFunctor.map p = 𝟙 _ := by
    rw [← opFunctor.map_comp, hs, opFunctor.map_id]
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp _ hs'
  intro x
  obtain ⟨y, rfl⟩ := (opObjEquiv (X := S)).symm.surjective x
  let z := s.app (op ⦋0⦌) y
  have hy : p.app (op ⦋0⦌) z = y := ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y
  have hx : (opFunctor.map p).app (op ⦋0⦌) ((opFunctor.map s).app (op ⦋0⦌) (opObjEquiv.symm y)) = opObjEquiv.symm y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs' _) (opObjEquiv.symm y)
  apply (isFiberInitial_iff _ hx).2
  let e := oppositeVertexFiberIso p y
  let w := strictFiberVertex p z hy
  have hw : e.hom.app (op ⦋0⦌) (opObjEquiv.symm w) =
      strictFiberVertex (opFunctor.map p) ((opFunctor.map s).app (op ⦋0⦌) (opObjEquiv.symm y)) hx := by
    let F := pullback.fst (opFunctor.map p) (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ S.op)
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, strictFiberVertex_fst]
      change (e.hom ≫ F).app (op ⦋0⦌) (opObjEquiv.symm w) = _
      rw [oppositeVertexFiberIso_hom_fst]
      change opObjEquiv.symm ((pullback.fst p (SSet.const y)).app (op ⦋0⦌) w) = _
      rw [strictFiberVertex_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hw]
  exact (isInitial_iff_of_iso e _).1 (isInitial_op_of_isFinal (hFinal y hy))

/-- Every strict section of a trivial Kan fibration is a left adjoint to that fibration. -/
theorem isQuasicategoryLeftAdjoint_section_trivial {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : trivialKanFibrations p) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsQuasicategoryLeftAdjoint s p := by
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    (isRightFibration_of_trivialKanFibrations hp)).1
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hCart s hs
  intro x
  let z := s.app (op ⦋0⦌) x
  let c : (Δ[0] : SSet.{u}) ⟶ S := SSet.const (p.app (op ⦋0⦌) z)
  change IsInitial (pullback p c) (strictFiberVertex p z rfl)
  apply (isInitial_iff_of_trivialKanFibrations
    (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback p c) hp) _).2
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let h := stdSimplex.isTerminalObj₀.{u}.isTerminalObj opFunctor
  intro n f _
  exact ⟨h.from _, h.hom_ext _ _⟩

theorem isQuasicategoryLeftAdjoint_trivial_section {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : trivialKanFibrations p) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsQuasicategoryLeftAdjoint p s := by
  have hop : trivialKanFibrations (opFunctor.map p) := by
    change modelCategoryQuillen.I.rlp p at hp
    change modelCategoryQuillen.I.rlp (opFunctor.map p)
    rw [← rlp_monomorphisms] at hp ⊢
    exact (rlp_monomorphisms_op_iff p).2 hp
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : InnerFibration (opFunctor.map p) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_of_trivialKanFibrations hop)).1.innerFibration
  let : X.op.Quasicategory := quasicategory_of_innerFibration (opFunctor.map p)
  let : InnerFibration p :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
      (isRightFibration_of_trivialKanFibrations hp)).1.innerFibration
  let : X.Quasicategory := quasicategory_of_innerFibration p
  apply isQuasicategoryLeftAdjoint_of_op
  refine isQuasicategoryLeftAdjoint_section_trivial hop (opFunctor.map s) ?_
  rw [← opFunctor.map_comp, hs, opFunctor.map_id]

end

end HigherToposTheory

/-! ## The right adjoint to time-one restriction -/

namespace HigherToposTheory.LeftExtensionCylinder

noncomputable section

variable {A B : SSet.{u}} (δ : A ⟶ B) (D : SSet.{u})

private abbrev diagramRetraction := (pre (retraction δ)).app D
private abbrev targetRestriction := (pre (targetIn δ)).app D

private theorem diagramRetraction_section : diagramRetraction δ D ≫ targetRestriction δ D = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← pre_map, targetIn_retraction, pre_id, NatTrans.id_app]

private theorem diagramRetraction_arrow :
    diagramRetraction δ D ≫ diagramArrow δ D =
      (pre δ).app D ≫ curry (snd (Δ[1] : SSet.{u}) ((ihom A).obj D)) := by
  rw [diagramArrow_comp, ← NatTrans.comp_app, ← pre_map, prismIn_retraction, pre_map,
    NatTrans.comp_app, uncurry_pre_app]
  change curry (curry ((α_ A Δ[1] _).inv ≫ (fst A Δ[1] ▷ _) ≫
    uncurry ((pre δ).app D))) = _
  have h : (α_ A Δ[1] ((ihom B).obj D)).inv ≫ (fst A Δ[1] ▷ ((ihom B).obj D)) =
      A ◁ snd (Δ[1] : SSet.{u}) ((ihom B).obj D) := rfl
  rw [← Category.assoc, h, curry_natural_left, curry_uncurry, ← curry_natural_left, whiskerLeft_snd]

private theorem targetFiberComparison (x : ((ihom B).obj D) _⦋0⦌) :
    IsPullback
      (pullback.fst (targetRestriction δ D) (SSet.const x : Δ[0] ⟶ _) ≫ diagramArrow δ D)
      (pullback.snd (targetRestriction δ D) (SSet.const x : Δ[0] ⟶ _))
      (arrowEndpoint ((ihom A).obj D) 1)
      (SSet.const (((pre δ).app D).app (op ⦋0⦌) x) : Δ[0] ⟶ _) := by
  rw [← SSet.const_comp]
  exact (IsPullback.of_hasPullback (targetRestriction δ D) (SSet.const x)).paste_horiz
    (isPullback_diagramArrow δ D)

private theorem identityToFixedTarget (X : SSet.{u}) (y : X _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫ overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
      pullback.fst (arrowEndpoint X 1) (SSet.const y) =
      SSet.const y ≫ curry (snd (Δ[1] : SSet.{u}) X) := by
  rw [overcategoryToFixedTargetArrowFiber, ← Category.assoc]
  change (actualPointOvercategoryIdentity y ≫ fatOvercategoryComparison (SSet.const y)) ≫
    fixedTargetFatHomEquiv (SSet.const y) _ (𝟙 _) ≫ pullback.fst _ _ = _
  rw [← Category.assoc, ← fixedTargetFatHomEquiv_natural, Category.comp_id]
  simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, Equiv.coe_fn_mk,
    pullback.lift_fst, targetCylinderEquiv]
  rw [fatOvercategoryHomEquiv_comparison, actualPointOvercategoryIdentity_evaluation, SSet.comp_const,
    SSet.comp_const, SSet.comp_const, ← curry_natural_left, whiskerLeft_snd, SSet.comp_const]

set_option maxHeartbeats 1200000 in
private theorem diagramRetraction_fiber_final [D.Quasicategory]
    (x : ((ihom B).obj D) _⦋0⦌)
    (hx : (targetRestriction δ D).app (op ⦋0⦌)
      ((diagramRetraction δ D).app (op ⦋0⦌) x) = x) :
    IsFinal (pullback (targetRestriction δ D) (SSet.const x : Δ[0] ⟶ _))
      (strictFiberVertex (targetRestriction δ D) ((diagramRetraction δ D).app (op ⦋0⦌) x) hx) := by
  let C := (ihom A).obj D
  let q := targetRestriction δ D
  let r := diagramRetraction δ D
  let z := r.app (op ⦋0⦌) x
  let y := ((pre δ).app D).app (op ⦋0⦌) x
  let e := (targetFiberComparison δ D x).isoPullback
  let v := strictFiberVertex q z hx
  let k := actualPointOvercategoryIdentity y
  let c := SSet.yonedaEquiv k
  let L := overcategoryToFixedTargetArrowFiber (SSet.const y)
  let : C.Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let hCocart : HigherToposTheory.IsCocartesianFibration (arrowEndpoint C 1) :=
    isCartesianFibration_op_arrowEndpoint
  let : InnerFibration (arrowEndpoint C 1) :=
    ⟨((isCocartesianFibration_iff_shared _).1 hCocart).1⟩
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) (SSet.const y : Δ[0] ⟶ C)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (mem_innerFibrations _)⟩
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (fixedTargetArrowFiber (SSet.const y : Δ[0] ⟶ C)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) (SSet.const y))
  have hc : IsFinal (simplicialOvercategory (SSet.const y : Δ[0] ⟶ C)) c := by
    let i := simplicialOvercategoryIsoShared (SSet.const y : Δ[0] ⟶ C)
    have hk : k = SSet.const (pointOvercategoryIdentity y) ≫ i.inv := by
      rw [i.eq_comp_inv]
      exact actualPointOvercategoryIdentity_shared y
    dsimp only [c]
    rw [hk, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (isFinal_pointOvercategoryIdentity y).map_iso i.symm
  have hLc : IsFinal _ (L.app (op ⦋0⦌) c) := by
    apply (SimplicialMap.isHFinal_iff_isFinal _).1
    apply (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const y))) c).2
    let : (simplicialOvercategory (SSet.const y : Δ[0] ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    exact (SimplicialMap.isHFinal_iff_isFinal _).2 hc
  have hMap : SSet.const v ≫ e.hom = k ≫ L := by
    apply pullback.hom_ext
    · have hFst : (SSet.const v : Δ[0] ⟶ _) ≫ pullback.fst q (SSet.const x) = SSet.const z := by
        rw [SSet.const_comp, strictFiberVertex_fst]
      rw [Category.assoc, show e.hom ≫ pullback.fst _ _ = _ from
        (targetFiberComparison δ D x).isoPullback_hom_fst, ← Category.assoc, hFst,
        ← SSet.const_comp (g := r), Category.assoc, diagramRetraction_arrow,
        ← Category.assoc, SSet.const_comp, Category.assoc k]
      exact (identityToFixedTarget C y).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hv : e.hom.app (op ⦋0⦌) v = L.app (op ⦋0⦌) c := by
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hMap
  have hv' : IsFinal _ (e.hom.app (op ⦋0⦌) v) := hv.symm ▸ hLc
  have h := hv'.map_iso e.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) v
  change e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) v) = v at he
  change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) v)) at h
  change IsFinal _ v
  rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The time-one restriction is left adjoint to precomposition with the actual
cylinder retraction. -/
theorem targetRestriction_isLeftAdjoint [D.Quasicategory] :
    IsQuasicategoryLeftAdjoint ((pre (targetIn δ)).app D) ((pre (retraction δ)).app D) := by
  let : ((ihom B).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom B D
  exact isQuasicategoryLeftAdjoint_of_fiberFinalSection (isCocartesianFibration_targetRestriction δ D)
    (diagramRetraction δ D) (diagramRetraction_section δ D)
    (fun x hx ↦ diagramRetraction_fiber_final δ D x hx)

end

end HigherToposTheory.LeftExtensionCylinder

/-! ## Transport of the pointwise adjunction -/

namespace HigherToposTheory.LeftKanExtension

open PointwiseKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

noncomputable section

variable {A B Q D : SSet.{u}} {δ : A ⟶ B} {p : Q ⟶ Δ[1]}
    (k : LeftExtensionCylinder δ ⟶ Q)
    (hk : k ≫ p = LeftExtensionCylinder.projection δ)

private def sourceComparison : A ⟶ (fullSubcategory Q (zeroVertices p) : SSet.{u}) :=
  (isPullback_cylinder_source δ).isoPullback.hom ≫
    ((Over.pullback zeroEndpoint.{u}).map (Over.homMk k hk :
      Over.mk (LeftExtensionCylinder.projection δ) ⟶ Over.mk p)).left ≫
    (zeroFiberIsoFullSubcategory p).hom

@[reassoc]
private theorem sourceComparison_ι :
    sourceComparison k hk ≫ (fullSubcategory Q (zeroVertices p)).ι =
      LeftExtensionCylinder.sourceIn δ ≫ k := by
  unfold sourceComparison
  simp only [Category.assoc, zeroFiberIsoFullSubcategory_hom_ι, Over.pullback_map_left,
    Over.mk_hom, Over.homMk_left]
  change (isPullback_cylinder_source δ).isoPullback.hom ≫
    pullback.lift _ _ _ ≫ pullback.fst p zeroEndpoint = _
  rw [pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst, LeftExtensionCylinder.sourceIn, Category.assoc]

private theorem innerAnodyne_sourceComparison (hi : innerAnodyneExtensions k) :
    innerAnodyneExtensions (sourceComparison k hk) := by
  apply innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
  apply innerAnodyneExtensions.comp_mem _ _ _ (innerAnodyneExtensions.of_isIso _)
  exact zeroFiberMap_innerAnodyne _ _ k hi hk

private theorem trivial_of_innerAnodyne_pre [D.Quasicategory]
    {V W : SSet.{u}} {i : V ⟶ W} (hi : innerAnodyneExtensions i) :
    trivialKanFibrations ((pre i).app D) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact hi.rlp_pre

private theorem isofibration_sectionRestriction [D.Quasicategory]
    {V W : SSet.{u}} (i : V ⟶ W) [Mono i] (G : W ⟶ ⊤_ SSet.{u}) :
    SSet.quasicategoryIsofibrations (sectionSpaceRestriction i (terminal.from D) G) := by
  let e := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (i ≫ G)
  have h : sectionSpaceRestriction i (terminal.from D) G ≫ e₀.hom =
      e.hom ≫ (pre i).app D := terminalSectionSpaceIso_restriction i G
  exact (SSet.quasicategoryIsofibrations.arrow_mk_iso_iff (Arrow.isoMk e e₀ h.symm)).2
    (quasicategoryIsofibrations_pre_of_mono i D)

private theorem extends_of_lifts [Q.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty Q.HomotopyCategory)
    {W : SSet.{u}}
    (q : sectionSpace (terminal.from D) ((fullSubcategory Q P).ι ≫ terminal.from Q) ⟶ W)
    (hq : trivialKanFibrations q)
    (t : W ⟶ (pointwiseExtensions P (terminal.from D) (terminal.from Q) : SSet.{u}))
    (ht : t ≫ (pointwiseExtensions P (terminal.from D) (terminal.from Q)).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι (terminal.from D) (terminal.from Q) ≫ q =
        𝟙 W) :
    HasPointwiseExtensions P (terminal.from D) (terminal.from Q) := by
  let G := terminal.from Q
  let f := terminal.from D
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let X := pointwiseExtensions P f G
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations f :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  let : (pointwiseExtensionObjects P f G).IsClosedUnderIsomorphisms :=
    pointwiseExtensionObjects_isClosedUnderIsomorphisms P f G hp
  have hrlp : (monomorphisms SSet.{u}).rlp q := by
    change SSet.modelCategoryQuillen.I.rlp q at hq
    rwa [SSet.rlp_monomorphisms]
  intro F hF
  let y := (strictSectionVertexEquiv f (j ≫ G)).symm ⟨F, hF⟩
  let y' := (q ≫ t).app (op ⦋0⦌) y
  let z := X.ι.app (op ⦋0⦌) y'
  have hz : pointwiseExtensionObjects P f G (SSet.HomotopyCategory.mk z) :=
    (mem_fullSubcategory_obj_zero _ _).1 y'.property
  have hbase : (SSet.const (r.app (op ⦋0⦌) z) : Δ[0] ⟶ _) ≫ q = SSet.const y ≫ q := by
    have hv : (SSet.const y : Δ[0] ⟶ _) ≫ q ≫ t ≫ X.ι ≫ r ≫ q = SSet.const y ≫ q := by
      rw [ht, Category.comp_id]
    simpa only [z, y', NatTrans.comp_app, types_comp_apply, ← Category.assoc, SSet.const_comp] using hv
  obtain ⟨H, H₀, H₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hrlp hbase rfl
  let e : coherentIso.{u} ⟶ _ := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
  have he₀ : (SSet.const coherentIso.x₀ : Δ[0] ⟶ _) ≫ e = SSet.const (r.app (op ⦋0⦌) z) := by
    rw [← H₀, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  have he₁ : (SSet.const coherentIso.x₁ : Δ[0] ⟶ _) ≫ e = SSet.const y := by
    rw [← H₁, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  let sq : CommSq (SSet.const z) coherentIso.sourceInclusion r e := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, he₀, SSet.const_comp]⟩
  have := ((quasicategoryIsofibrations_iff r).1 (isofibration_sectionRestriction j G)).2
  obtain ⟨L⟩ := (HasLiftingProperty.sq_hasLift sq).exists_lift
  let z' := L.l.app (op ⦋0⦌) coherentIso.x₁
  have hL₀ : L.l.app (op ⦋0⦌) coherentIso.x₀ = z := by
    simpa only [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv L.fac_left
  have hL₁ : r.app (op ⦋0⦌) z' = y := by
    have h := congrArg (fun a => SSet.yonedaEquiv ((SSet.const coherentIso.x₁ : Δ[0] ⟶ _) ≫ a))
      L.fac_right
    rw [he₁, SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h
    exact h
  let : IsIso (SSet.HomotopyCategory.homMk coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  let iso := (SSet.mapHomotopyCategory L.l).mapIso (asIso (SSet.HomotopyCategory.homMk coherentIso.hom))
  have hz' : pointwiseExtensionObjects P f G (SSet.HomotopyCategory.mk z') := by
    change pointwiseExtensionObjects P f G ((SSet.mapHomotopyCategory L.l).obj
      (SSet.HomotopyCategory.mk coherentIso.x₁))
    apply (pointwiseExtensionObjects P f G).prop_of_iso iso
    change pointwiseExtensionObjects P f G (SSet.HomotopyCategory.mk (L.l.app _ coherentIso.x₀))
    rwa [hL₀]
  have hF₀ : j ≫ (strictSectionVertexEquiv f G z').val = F := by
    rw [← strictSectionVertexEquiv_restriction, hL₁, Equiv.apply_symm_apply]
  refine ⟨(strictSectionVertexEquiv f G z').val, ?_⟩
  rw [← hF₀]
  exact (mem_pointwiseExtensions_vertex P f G _).1 ((mem_fullSubcategory_obj_zero _ _).2 hz')

end

end HigherToposTheory.LeftKanExtension

/-! ## The left Kan extension adjunction -/

namespace HigherToposTheory.LeftKanExtension

open PointwiseKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

noncomputable section

variable {A B Q D : SSet.{u}} {δ : A ⟶ B} {p : Q ⟶ Δ[1]} [Q.Quasicategory] [D.Quasicategory]
    {k : LeftExtensionCylinder δ ⟶ Q}

set_option maxHeartbeats 1500000 in
/-- The prescribed whole cylinder family is left adjoint to restriction
to the time-zero copy of the original source. -/
theorem cylinderFamily_isLeftAdjoint (hi : innerAnodyneExtensions k)
    (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (l : (ihom A).obj D ⟶ zeroFiberLeftKanDiagrams p D)
    (hl : l ≫ diagramRestriction p D k = 𝟙 _) :
    IsQuasicategoryLeftAdjoint (l ≫ cylinderFamily p D k)
      ((pre (LeftExtensionCylinder.sourceIn δ)).app D) := by
  let P := zeroVertices p
  let j := (fullSubcategory Q P).ι
  let f := terminal.from D
  let G := terminal.from Q
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let e := terminalSectionSpaceIso (D := D) G
  let r := sectionSpaceRestriction j f G
  let q := e₀.hom ≫ (pre (sourceComparison k hk)).app D
  let u := e.hom ≫ (pre k).app D
  let X := pointwiseExtensions P f G
  let v : (ihom A).obj D ⟶ sectionSpace f G :=
    l ≫ (fullSubcategory _ (zeroFiberLeftKanObjects p D)).ι ≫ e.inv
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))
  have hu : trivialKanFibrations u :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e.hom)
      (trivial_of_innerAnodyne_pre hi)
  have hquot : r ≫ q = u ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D := by
    have hr : r ≫ e₀.hom = e.hom ≫ (pre j).app D := terminalSectionSpaceIso_restriction j G
    change r ≫ e₀.hom ≫ _ = (e.hom ≫ _) ≫ _
    rw [← Category.assoc, hr, Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map,
      sourceComparison_ι, pre_map, NatTrans.comp_app]
  have hv : v ≫ u = l ≫ cylinderFamily p D k := by
    simp [v, u, cylinderFamily, Category.assoc]
  let t : (ihom A).obj D ⟶ (X : SSet.{u}) :=
    Subcomplex.lift v (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      let y := l.app (op ⦋0⦌) x
      have hy := (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects p D) y.val).1 y.property
      let w := v.app (op ⦋0⦌) x
      have he : e.hom.app (op ⦋0⦌) w = y.val := by
        change (v ≫ e.hom).app (op ⦋0⦌) x = _
        simp [v, Category.assoc]
        rfl
      have he' : SSet.functionSpaceVertexEquiv Q D (strictSectionVertexEquiv f G w).val = y.val :=
        (strictSectionVertex_projection f G w).trans he
      change pointwiseExtensionObjects P f G (SSet.HomotopyCategory.mk w)
      have hk' : IsLeftKanFromZeroFiber p ((SSet.functionSpaceVertexEquiv Q D).symm y.val) := hy
      rw [← he', Equiv.symm_apply_apply] at hk'
      exact (isLeftKanFromZeroFiber_iff_pointwise p _).1 hk')
  have ht : t ≫ X.ι = v := Subcomplex.lift_ι _ _
  have hsec : t ≫ X.ι ≫ r ≫ q = 𝟙 _ := by
    rw [← Category.assoc t X.ι, ht, hquot, ← Category.assoc, hv, Category.assoc]
    exact hl
  have h := extends_of_lifts P q hq t hsec
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations f :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  let m := X.ι ≫ r
  have hm : trivialKanFibrations m := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G h).hom)
  let a := t ≫ m
  have ha : a ≫ q = 𝟙 _ := by rw [Category.assoc]; exact hsec
  let : Mono a := mono_of_mono_fac ha
  have hrlp : (monomorphisms SSet.{u}).rlp m := by
    change SSet.modelCategoryQuillen.I.rlp m at hm
    rwa [SSet.rlp_monomorphisms]
  let sq : CommSq t a m (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  obtain ⟨s⟩ := ((hrlp a inferInstance).sq_hasLift sq).exists_lift
  have hsImage := pointwiseExtensionSection_essImage P f G hp s.l s.fac_right hrlp
  have S : IsQuasicategoryLeftAdjoint (s.l ≫ X.ι) r :=
    pointwiseKanExtensionSection_isLeftAdjoint P f G hp _ (by
      rw [Category.assoc]; exact s.fac_right) hsImage
  have hrlpu : (monomorphisms SSet.{u}).rlp u := by
    change SSet.modelCategoryQuillen.I.rlp u at hu
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨b, _, hb, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlpu
  let : ((ihom A).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : ((ihom (LeftExtensionCylinder δ)).obj D).Quasicategory :=
    HigherToposTheory.quasicategory_ihom _ _
  have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_section_trivial hq a ha)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ S (isQuasicategoryLeftAdjoint_trivial_section hu b hb))
  have hLeft : a ≫ (s.l ≫ X.ι) ≫ u = l ≫ cylinderFamily p D k := by
    simp only [Category.assoc]
    rw [← Category.assoc a s.l, s.fac_left, ← Category.assoc t X.ι, ht, hv]
  have hRight : (b ≫ r) ≫ q = (pre (LeftExtensionCylinder.sourceIn δ)).app D := by
    rw [Category.assoc, hquot, ← Category.assoc, hb, Category.id_comp]
  rwa [hLeft, hRight] at hcomp

/-- **HTT Proposition 4.3.3.7.** The time-one restriction of a supplied
left Kan extension family along an arbitrary simplicial map is left adjoint
to precomposition with the actual map. -/
theorem leftKanExtension_isLeftAdjoint (hi : innerAnodyneExtensions k)
    (hk : k ≫ p = LeftExtensionCylinder.projection δ)
    (l : (ihom A).obj D ⟶ zeroFiberLeftKanDiagrams p D)
    (hl : l ≫ diagramRestriction p D k = 𝟙 _) :
    IsQuasicategoryLeftAdjoint
      ((l ≫ cylinderFamily p D k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app D)
      ((pre δ).app D) := by
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (cylinderFamily_isLeftAdjoint hi hk l hl)
    (LeftExtensionCylinder.targetRestriction_isLeftAdjoint δ D)
  rw [← NatTrans.comp_app, ← pre_map, LeftExtensionCylinder.sourceIn_retraction] at h
  exact h

end

end HigherToposTheory.LeftKanExtension
