module

public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.NCategoryCharacterizations
public import LeanFormalizations.Quasicategories.InternalHomPushout
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Relative homotopy and the actual strict restriction fiber over a point

Formalizes the proof-level comparison in the
[HTT §2.3.4 preamble](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=124)
(April 9, 2017, printed p. 106 / PDF p. 124, immediately before Definition 2.3.4.1)
and the terminal-base specialization of the relative homotopy relation in §2.3.3.

For any simplicial monomorphism `i : A ⟶ B`, quasicategory `C`, boundary map `w : A ⟶ C`,
and extensions `f, g : B ⟶ C` with `i ≫ f = w` and `i ≫ g = w`, the literal strict fiber
`fixedRestriction i w = pullback (functionSpaceDiagramPoint w) ((pre i).app C)` is a
quasicategory (`fixedRestriction_quasicategory`), and `f` and `g` are homotopic relative to
`i` over the terminal object (`IsHomotopicRelOver (terminal.from C) i w (terminal.from B) f g`)
if and only if their literal lifted points `fixedPoint i w f hf` and `fixedPoint i w g hg`
are isomorphic in `HomotopyCategory (fixedRestriction i w)`
(`isHomotopicRelOver_iff_fixedRestriction_iso`).

We also record the specializations to every boundary inclusion `∂Δ[m] ↪ Δ[m]`
(`isHomotopicRelOver_boundary_iff_fixedRestriction_iso`,
`isHomotopicRelBoundary_iff_fixedRestriction_iso`), to skeleton inclusions
`(K.skeleton n).ι : K.skeleton n ↪ K` (`isHomotopicRelOver_skeleton_iff_fixedRestriction_iso`)
and `Subcomplex.homOfLE : K.skeleton m ↪ K.skeleton n`
(`isHomotopicRelOver_skeletonLE_iff_fixedRestriction_iso`), and to
`IsHomotopicRelSkeleton` (`isHomotopicRelSkeleton_iff_fixedRestriction_iso`).

## Scope

This module proves the terminal-base strict-fiber comparison for arbitrary simplicial
monomorphisms using the original boundary, endpoints, and pullback. It does not assert
an arbitrary-base comparison for §2.3.3 or a raw-Joyal-cylinder comparison (tracked
separately on Hub #4091).

## Attribution

Adapted from Yonoha's problem formulation, source assembly, and verified normal-import
preflight kernel on Hub #4119:
* Problem formulation and acceptance controls:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4119
* Source assembly (`fixedRestriction`, `fixedFamilyEquiv`, `fixedRestriction_quasicategory`,
  `edge_iff_tracks`, and endpoint cancellation route):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4119#issuecomment-8039059991
* Verified normal-import preflight kernel (`fixedFamilyEquiv`, `fixedFamilyEquiv_natural`,
  `fixedRestriction_quasicategory`, `fixedPoint`, `fixedPoint_fst`, `fixedPoint_snd`,
  `fixedPoint_family`, `source_iff`, `target_iff`, `edge_iff_tracks`,
  `isHomotopicRelOver_iff_fixedRestriction_iso`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4119#issuecomment-8043720928
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyStrictFiber

noncomputable section

/-- The actual strict fiber of the original restriction map `(pre i).app C` over
`functionSpaceDiagramPoint w : Δ[0] ⟶ (ihom A).obj C`. -/
abbrev fixedRestriction {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C) :=
  pullback (functionSpaceDiagramPoint w) ((pre i).app C)

/-- Natural bijection between `K`-parameterized families in `fixedRestriction i w` and
maps `H : B ⊗ K ⟶ C` whose restriction along `i ▷ K` is constant with value `w`. -/
@[expose]
def fixedFamilyEquiv {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (K : SSet.{u}) :
    (K ⟶ fixedRestriction i w) ≃
      {H : B ⊗ K ⟶ C // (i ▷ K) ≫ H = fst A K ≫ w} where
  toFun k := ⟨uncurry (k ≫ pullback.snd _ _), by
    have hp : k ≫ pullback.fst (functionSpaceDiagramPoint w) ((pre i).app C) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← uncurry_pre_app, Category.assoc, ← pullback.condition,
      ← Category.assoc, hp, uncurry_functionSpaceDiagramPoint]⟩
  invFun H := pullback.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (curry H.val) (by
      apply uncurry_injective
      rw [uncurry_functionSpaceDiagramPoint, uncurry_pre_app,
        uncurry_curry, H.property])
  left_inv k := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pullback.lift_snd, curry_uncurry]
  right_inv H := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.snd _ _) = H.val
    rw [pullback.lift_snd, uncurry_curry]

/-- Naturality of `fixedFamilyEquiv` with respect to precomposition in the parameter `K`. -/
theorem fixedFamilyEquiv_natural {A B C K L : SSet.{u}}
    (i : A ⟶ B) (w : A ⟶ C) (t : L ⟶ K) (k : K ⟶ fixedRestriction i w) :
    ((fixedFamilyEquiv i w L) (t ≫ k)).val =
      (B ◁ t) ≫ ((fixedFamilyEquiv i w K) k).val := by
  change uncurry ((t ≫ k) ≫ pullback.snd _ _) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

/-- For a simplicial monomorphism `i : A ⟶ B` and a quasicategory `C`, the strict
restriction fiber `fixedRestriction i w` is a quasicategory. -/
theorem fixedRestriction_quasicategory {A B C : SSet.{u}}
    [C.Quasicategory] (i : A ⟶ B) [Mono i] (w : A ⟶ C) :
    (fixedRestriction i w).Quasicategory := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  exact (quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback (functionSpaceDiagramPoint w)
      ((pre i).app C)).flip
    (quasicategoryIsofibrations_pre_of_mono i C)).1

private theorem diagramPoint_pre {A B C : SSet.{u}} (i : A ⟶ B) (f : B ⟶ C) :
    functionSpaceDiagramPoint f ≫ (pre i).app C =
      functionSpaceDiagramPoint (i ≫ f) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint,
    Equiv.apply_symm_apply] using functionSpaceVertexEquiv_pre i f

/-- The specified original diagram `f : B ⟶ C` with `i ≫ f = w`, represented as a
literal `0`-simplex in `fixedRestriction i w`. -/
@[expose]
def fixedPoint {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (f : B ⟶ C) (hf : i ≫ f = w) :
    (Δ[0] : SSet.{u}) ⟶ fixedRestriction i w :=
  pullback.lift (𝟙 _) (functionSpaceDiagramPoint f) (by
    rw [Category.id_comp, diagramPoint_pre, hf])

/-- The first pullback projection of `fixedPoint i w f hf` is the identity on `Δ[0]`. -/
@[simp] theorem fixedPoint_fst {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (f : B ⟶ C) (hf : i ≫ f = w) :
    fixedPoint i w f hf ≫ pullback.fst _ _ = 𝟙 _ := by
  rw [fixedPoint, pullback.lift_fst]

/-- The second pullback projection of `fixedPoint i w f hf` is `functionSpaceDiagramPoint f`. -/
@[simp] theorem fixedPoint_snd {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (f : B ⟶ C) (hf : i ≫ f = w) :
    fixedPoint i w f hf ≫ pullback.snd _ _ = functionSpaceDiagramPoint f := by
  rw [fixedPoint, pullback.lift_snd]

/-- Under `fixedFamilyEquiv`, `fixedPoint i w f hf` corresponds to `fst B Δ[0] ≫ f`. -/
theorem fixedPoint_family {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (f : B ⟶ C) (hf : i ≫ f = w) :
    ((fixedFamilyEquiv i w Δ[0]) (fixedPoint i w f hf)).val =
      fst B Δ[0] ≫ f := by
  change uncurry (fixedPoint i w f hf ≫ pullback.snd _ _) = _
  rw [fixedPoint_snd]
  have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [hconst, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

/-- The source face of an uncurried edge of an internal Hom is the initial end of the
cylinder. -/
theorem uncurry_face_source {B C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C) :
    uncurry (stdSimplex.δ (1 : Fin 2) ≫ f) =
      fst B Δ[0] ≫ ι₀ ≫ uncurry f := by
  simp only [uncurry_natural_left, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc, stdSimplex.δ_one_eq_const]

/-- The target face of an uncurried edge of an internal Hom is the final end of the
cylinder. -/
theorem uncurry_face_target {B C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C) :
    uncurry (stdSimplex.δ (0 : Fin 2) ≫ f) =
      fst B Δ[0] ≫ ι₁ ≫ uncurry f := by
  simp only [uncurry_natural_left, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc, stdSimplex.δ_zero_eq_const]

/-- Projection away from the point is a split epimorphism, so it can be cancelled. -/
theorem cancelPoint {B C : SSet.{u}} {f g : B ⟶ C}
    (h : fst B (Δ[0] : SSet.{u}) ≫ f = fst B Δ[0] ≫ g) : f = g := by
  let s : B ⟶ B ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hs : s ≫ fst B (Δ[0] : SSet.{u}) = 𝟙 B := by simp [s]
  simpa only [← Category.assoc, hs, Category.id_comp] using
    congrArg (fun m => s ≫ m) h

/-- The initial endpoint of a lifted edge `k : Δ[1] ⟶ fixedRestriction i w` is the
specified `fixedPoint i w f hf` if and only if the uncurried cylinder has initial end `f`. -/
theorem source_iff {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (f : B ⟶ C) (hf : i ≫ f = w) (k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction i w) :
    stdSimplex.δ (1 : Fin 2) ≫ k = fixedPoint i w f hf ↔
      ι₀ ≫ ((fixedFamilyEquiv i w Δ[1]) k).val = f := by
  have hk : ((fixedFamilyEquiv i w Δ[0]) (stdSimplex.δ (1 : Fin 2) ≫ k)).val =
      fst B Δ[0] ≫ ι₀ ≫ ((fixedFamilyEquiv i w Δ[1]) k).val := by
    change uncurry ((stdSimplex.δ (1 : Fin 2) ≫ k) ≫ pullback.snd _ _) = _
    rw [Category.assoc]
    exact uncurry_face_source _
  constructor
  · intro h
    have h' := congrArg (fun z => ((fixedFamilyEquiv i w Δ[0]) z).val) h
    rw [hk, fixedPoint_family] at h'
    exact cancelPoint h'
  · intro h
    apply (fixedFamilyEquiv i w Δ[0]).injective
    apply Subtype.ext
    rw [hk, fixedPoint_family, h]

/-- The final endpoint of a lifted edge `k : Δ[1] ⟶ fixedRestriction i w` is the
specified `fixedPoint i w g hg` if and only if the uncurried cylinder has final end `g`. -/
theorem target_iff {A B C : SSet.{u}} (i : A ⟶ B) (w : A ⟶ C)
    (g : B ⟶ C) (hg : i ≫ g = w) (k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction i w) :
    stdSimplex.δ (0 : Fin 2) ≫ k = fixedPoint i w g hg ↔
      ι₁ ≫ ((fixedFamilyEquiv i w Δ[1]) k).val = g := by
  have hk : ((fixedFamilyEquiv i w Δ[0]) (stdSimplex.δ (0 : Fin 2) ≫ k)).val =
      fst B Δ[0] ≫ ι₁ ≫ ((fixedFamilyEquiv i w Δ[1]) k).val := by
    change uncurry ((stdSimplex.δ (0 : Fin 2) ≫ k) ≫ pullback.snd _ _) = _
    rw [Category.assoc]
    exact uncurry_face_target _
  constructor
  · intro h
    have h' := congrArg (fun z => ((fixedFamilyEquiv i w Δ[0]) z).val) h
    rw [hk, fixedPoint_family] at h'
    exact cancelPoint h'
  · intro h
    apply (fixedFamilyEquiv i w Δ[0]).injective
    apply Subtype.ext
    rw [hk, fixedPoint_family, h]

/-- Recognition of an equivalence in the actual fiber `fixedRestriction i w` by its
vertexwise tracks in `C`. The first projection to `Δ[0]` is automatically invertible;
the second projection is the actual functor-space edge represented by the uncurried family. -/
theorem edge_iff_tracks {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (w : A ⟶ C)
    (k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction i w) :
    let : (fixedRestriction i w).Quasicategory := fixedRestriction_quasicategory i w
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) ↔
      ∀ b : B _⦋0⦌, Nonempty
        (Edge.mk' (cylinderEdge ((fixedFamilyEquiv i w Δ[1]) k).val b)).InvStruct := by
  let : (fixedRestriction i w).Quasicategory := fixedRestriction_quasicategory i w
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let a := functionSpaceDiagramPoint w
  let r := (pre i).app C
  let e := Edge.mk' (SSet.yonedaEquiv k)
  let H := uncurry (k ≫ pullback.snd a r)
  have hr : quasicategoryIsofibrations r := quasicategoryIsofibrations_pre_of_mono i C
  have h := isIso_iff_of_isPullback_of_quasicategoryIsofibrations
    (IsPullback.of_hasPullback a r) hr (homMk e)
  change IsIso (homMk e) ↔ IsIso (homMk (e.map (pullback.fst a r))) ∧
    IsIso (homMk (e.map (pullback.snd a r))) at h
  have hpt : IsIso (homMk (e.map (pullback.fst a r))) :=
    ((kanComplex_iff_quasicategory_and_isGroupoid (Δ[0] : SSet.{u})).1
      kanComplex_standardPoint).2.all_isIso _
  have hm : IsIso (homMk (e.map (pullback.snd a r))) ↔
      EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
    dsimp only [EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder, H]
    rw [curry_uncurry]
    rw [← edge_mem_equivalenceCore_iff_isIso_homMk (e.map (pullback.snd a r)),
      ← edge_mem_equivalenceCore_iff_isIso_homMk
        (Edge.mk' (SSet.yonedaEquiv (k ≫ pullback.snd a r)))]
    simp only [e, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
  change IsIso (homMk e) ↔ ∀ b : B _⦋0⦌,
    Nonempty (Edge.mk' (cylinderEdge H b)).InvStruct
  exact h.trans ((and_iff_right hpt).trans (hm.trans
    ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).trans
      (forall_congr' fun b => isIso_homMk_iff_nonempty_invStruct _))))

/-- Two vertices of a quasicategory are isomorphic in its homotopy category exactly when an
edge between them represents an isomorphism. -/
theorem points_iso_iff_edge {P : SSet.{u}} [P.Quasicategory]
    (x y : (Δ[0] : SSet.{u}) ⟶ P) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv x) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv y)) ↔
    ∃ k : (Δ[1] : SSet.{u}) ⟶ P,
      stdSimplex.δ (1 : Fin 2) ≫ k = x ∧
      stdSimplex.δ (0 : Fin 2) ≫ k = y ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) := by
  constructor
  · rintro ⟨j⟩
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom j.hom
    let k : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm e.edge
    refine ⟨k, ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp]
      simpa only [k, Equiv.apply_symm_apply, ← HomotopyCategory.objEquiv_symm_apply] using e.src_eq
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp]
      simpa only [k, Equiv.apply_symm_apply, ← HomotopyCategory.objEquiv_symm_apply] using e.tgt_eq
    · have hi : IsIso (homMk e) := by rw [he]; exact j.isIso_hom
      apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
      simpa only [k, Edge.mk'_edge, Equiv.apply_symm_apply] using
        (edge_mem_equivalenceCore_iff_isIso_homMk e).2 hi
  · rintro ⟨k, hx, hy, hi⟩
    have hs : P.δ 1 (SSet.yonedaEquiv k) = SSet.yonedaEquiv x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hx]
    have ht : P.δ 0 (SSet.yonedaEquiv k) = SSet.yonedaEquiv y := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hy]
    let e : P.Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) :=
      Edge.mk (SSet.yonedaEquiv k) hs ht
    let : IsIso (homMk e) := by
      apply (edge_mem_equivalenceCore_iff_isIso_homMk e).1
      simpa only [e, Edge.mk_edge, Edge.mk'_edge] using
        (edge_mem_equivalenceCore_iff_isIso_homMk _).2 hi
    exact ⟨asIso (homMk e)⟩

/-- **HTT §2.3.4 preamble (April 9, 2017, printed p. 106 / PDF p. 124).**
For any simplicial monomorphism `i : A ⟶ B`, quasicategory `C`, boundary map `w : A ⟶ C`,
and extensions `f, g : B ⟶ C` with `i ≫ f = w` and `i ≫ g = w`, the terminal-base relative
homotopy relation `IsHomotopicRelOver (terminal.from C) i w (terminal.from B) f g` holds
if and only if `fixedPoint i w f hf` and `fixedPoint i w g hg` are isomorphic in the
homotopy category of the actual strict restriction fiber `fixedRestriction i w`. -/
theorem isHomotopicRelOver_iff_fixedRestriction_iso {A B C : SSet.{u}}
    [C.Quasicategory] (i : A ⟶ B) [Mono i] (w : A ⟶ C)
    (f g : B ⟶ C) (hf : i ≫ f = w) (hg : i ≫ g = w) :
    IsHomotopicRelOver (terminal.from C) i w (terminal.from B) f g ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint i w f hf)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint i w g hg))) := by
  let : (fixedRestriction i w).Quasicategory := fixedRestriction_quasicategory i w
  rw [isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal i w _ f g,
    points_iso_iff_edge (fixedPoint i w f hf) (fixedPoint i w g hg)]
  constructor
  · rintro ⟨H, h₀, h₁, hw, hInv⟩
    let k := (fixedFamilyEquiv i w Δ[1]).symm ⟨H, hw⟩
    have hk : ((fixedFamilyEquiv i w Δ[1]) k).val = H :=
      congrArg Subtype.val (Equiv.apply_symm_apply (fixedFamilyEquiv i w Δ[1]) ⟨H, hw⟩)
    refine ⟨k, (source_iff i w f hf k).2 ?_,
      (target_iff i w g hg k).2 ?_, (edge_iff_tracks i w k).2 ?_⟩
    · rw [hk]; exact h₀
    · rw [hk]; exact h₁
    · rw [hk]; exact hInv
  · rintro ⟨k, h₀, h₁, hk⟩
    exact ⟨((fixedFamilyEquiv i w Δ[1]) k).val,
      (source_iff i w f hf k).1 h₀, (target_iff i w g hg k).1 h₁,
      ((fixedFamilyEquiv i w Δ[1]) k).property, (edge_iff_tracks i w k).1 hk⟩

/-- Specialization of `isHomotopicRelOver_iff_fixedRestriction_iso` to the boundary
inclusion `(boundary m).ι : ∂Δ[m] ↪ Δ[m]` for every `m : ℕ`. -/
theorem isHomotopicRelOver_boundary_iff_fixedRestriction_iso {C : SSet.{u}} [C.Quasicategory]
    (m : ℕ) (w : (∂Δ[m] : SSet.{u}) ⟶ C) (σ σ' : (Δ[m] : SSet.{u}) ⟶ C)
    (hσ : (boundary m).ι ≫ σ = w) (hσ' : (boundary m).ι ≫ σ' = w) :
    IsHomotopicRelOver (terminal.from C) (boundary m).ι w (terminal.from Δ[m]) σ σ' ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint (boundary m).ι w σ hσ)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint (boundary m).ι w σ' hσ'))) :=
  isHomotopicRelOver_iff_fixedRestriction_iso (boundary m).ι w σ σ' hσ hσ'

/-- Specialization matching the exact binder shape of condition (1) in `IsNCategory`
(HTT Definition 2.3.4.1): for `σ, σ' : Δ[m] ⟶ C` with equal boundaries
`(boundary m).ι ≫ σ = (boundary m).ι ≫ σ'`, relative homotopy over the point agrees with
isomorphism in the strict boundary-restriction fiber. -/
theorem isHomotopicRelBoundary_iff_fixedRestriction_iso {C : SSet.{u}} [C.Quasicategory]
    (m : ℕ) (σ σ' : (Δ[m] : SSet.{u}) ⟶ C) (h : (boundary m).ι ≫ σ = (boundary m).ι ≫ σ') :
    IsHomotopicRelOver (terminal.from C) (boundary m).ι ((boundary m).ι ≫ σ)
      (σ ≫ terminal.from C) σ σ' ↔
      Nonempty
        (HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint (boundary m).ι ((boundary m).ι ≫ σ) σ rfl)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary m).ι ((boundary m).ι ≫ σ) σ' h.symm))) := by
  have ht : σ ≫ terminal.from C = terminal.from (Δ[m] : SSet.{u}) :=
    terminal.hom_ext _ _
  rw [ht]
  exact isHomotopicRelOver_boundary_iff_fixedRestriction_iso m ((boundary m).ι ≫ σ) σ σ' rfl h.symm

/-- Specialization of `isHomotopicRelOver_iff_fixedRestriction_iso` to the skeleton inclusion
`(K.skeleton n).ι : K.skeleton n ↪ K` for any simplicial set `K` and `n : ℕ`. -/
theorem isHomotopicRelOver_skeleton_iff_fixedRestriction_iso {K C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (w : (K.skeleton n : SSet.{u}) ⟶ C) (f g : K ⟶ C)
    (hf : (K.skeleton n).ι ≫ f = w) (hg : (K.skeleton n).ι ≫ g = w) :
    IsHomotopicRelOver (terminal.from C) (K.skeleton n).ι w (terminal.from K) f g ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint (K.skeleton n).ι w f hf)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint (K.skeleton n).ι w g hg))) :=
  isHomotopicRelOver_iff_fixedRestriction_iso (K.skeleton n).ι w f g hf hg

/-- Specialization of `isHomotopicRelOver_iff_fixedRestriction_iso` to the skeleton-step
inclusion `Subcomplex.homOfLE (K.skeleton.monotone hle) : K.skeleton m ↪ K.skeleton n`. -/
theorem isHomotopicRelOver_skeletonLE_iff_fixedRestriction_iso {K C : SSet.{u}} [C.Quasicategory]
    {m n : ℕ} (hle : m ≤ n) (w : (K.skeleton m : SSet.{u}) ⟶ C)
    (f g : (K.skeleton n : SSet.{u}) ⟶ C)
    (hf : Subcomplex.homOfLE (K.skeleton.monotone hle) ≫ f = w)
    (hg : Subcomplex.homOfLE (K.skeleton.monotone hle) ≫ g = w) :
    IsHomotopicRelOver (terminal.from C) (Subcomplex.homOfLE (K.skeleton.monotone hle)) w
      (terminal.from (K.skeleton n : SSet.{u})) f g ↔
      Nonempty
        (HomotopyCategory.mk
          (SSet.yonedaEquiv (fixedPoint (Subcomplex.homOfLE (K.skeleton.monotone hle)) w f hf)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (Subcomplex.homOfLE (K.skeleton.monotone hle)) w g hg))) :=
  isHomotopicRelOver_iff_fixedRestriction_iso
    (Subcomplex.homOfLE (K.skeleton.monotone hle)) w f g hf hg

/-- Specialization of `isHomotopicRelOver_iff_fixedRestriction_iso` to `IsHomotopicRelSkeleton`
(HTT Proposition 2.3.4.7 / Corollary 2.3.4.8): for maps `f, g : K ⟶ C` agreeing on
`K.skeleton n.toNat`, `IsHomotopicRelSkeleton n f g` holds if and only if their restrictions to
`K.skeleton (n + 1).toNat` are isomorphic in the strict restriction fiber over `K.skeleton n.toNat`. -/
theorem isHomotopicRelSkeleton_iff_fixedRestriction_iso {K C : SSet.{u}} [C.Quasicategory]
    (n : ℤ) (f g : K ⟶ C) (h : (K.skeleton n.toNat).ι ≫ f = (K.skeleton n.toNat).ι ≫ g) :
    let i := Subcomplex.homOfLE (K.skeleton.monotone (by omega : n.toNat ≤ (n + 1).toNat))
    let fₙ := (K.skeleton (n + 1).toNat).ι ≫ f
    let gₙ := (K.skeleton (n + 1).toNat).ι ≫ g
    IsHomotopicRelSkeleton n f g ↔
      Nonempty
        (HomotopyCategory.mk (SSet.yonedaEquiv (fixedPoint i (i ≫ fₙ) fₙ rfl)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint i (i ≫ fₙ) gₙ (by
              simpa only [i, fₙ, gₙ, ← Category.assoc, Subcomplex.homOfLE_ι] using h.symm)))) := by
  intro i fₙ gₙ
  have hfg : i ≫ gₙ = i ≫ fₙ := by
    simpa only [i, fₙ, gₙ, ← Category.assoc, Subcomplex.homOfLE_ι] using h.symm
  have ht : fₙ ≫ terminal.from C = terminal.from (K.skeleton (n + 1).toNat : SSet.{u}) :=
    terminal.hom_ext _ _
  dsimp only [IsHomotopicRelSkeleton]
  change IsHomotopicRelOver (terminal.from C) i (i ≫ fₙ) (fₙ ≫ terminal.from C) fₙ gₙ ↔ _
  rw [ht]
  exact isHomotopicRelOver_iff_fixedRestriction_iso i (i ≫ fₙ) fₙ gₙ rfl hfg

end

end HigherToposTheory.RelativeHomotopyStrictFiber
