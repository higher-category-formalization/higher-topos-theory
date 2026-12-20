/-
The last outer horn comparison uses Keima Akasaka's shared proof in
LeanFormalizations/Quasicategories/PointOvercategoryFinal.lean at add9228c.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.SliceEquivalences
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.AssociatedProductTriangles
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Representable right fibrations and right adjoints

[HTT §5.2.4, April 2017, printed pp. 350–351](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368).
Representability is finality in the total simplicial set of a right fibration.
For Lemma 5.2.4.1 both restrictions of the literal product triangle to
fixed-target arrow fibers are trivial Kan fibrations. The fixed-target
comparison transports finality to the ordinary point slices over the
same base.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A right fibration is representable when its total space has a final vertex. -/
@[expose]
def IsRepresentableRightFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  IsRightFibration p ∧ ∃ e : E _⦋0⦌, IsFinal E e

/-- The projection of the actual overcategory of a vertex is representable. -/
theorem isRepresentableRightFibration_pointOvercategory {D : SSet.{u}} [D.Quasicategory]
    (y : D _⦋0⦌) :
    IsRepresentableRightFibration (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) := by
  let p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  exact ⟨isRightFibration_simplicialOvercategoryProjection p, _,
    (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y).map_iso
      (simplicialOvercategoryIsoShared p).symm⟩

/-- Postcomposition on the Book point overcategories of a right fibration is a trivial
Kan fibration. The shared comparison respects the actual postcomposition map. -/
theorem trivialKanFibrations_pointOvercategoryPostcomp {E D : SSet.{u}} {p : E ⟶ D}
    (hp : IsRightFibration p) (e : (Δ[0] : SSet.{u}) ⟶ E) :
    trivialKanFibrations (simplicialOvercategoryPostcomp e p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  let comparison :=
    Arrow.isoMk' (simplicialOvercategoryPostcomp e p)
      (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp e p)
      (simplicialOvercategoryIsoShared e) (simplicialOvercategoryIsoShared (e ≫ p))
      (simplicialOvercategoryIsoShared_postcomp e p).symm
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff comparison).2
    (LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
      ((isRightFibration_iff_rightFibrations p).1 hp) e)

private theorem exists_final_iff_of_trivialKanFibration {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) :
    (∃ x : X _⦋0⦌, IsFinal X x) ↔ ∃ y : Y _⦋0⦌, IsFinal Y y := by
  have lifts := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)
  constructor
  · rintro ⟨x, hx⟩
    let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
    let i := a ≫ f
    have hi : Mono i := stdSimplex.isTerminalObj₀.mono_from _
    let sq : CommSq a i f (𝟙 Y) := ⟨(Category.comp_id _).symm⟩
    obtain ⟨l⟩ := ((lifts i hi).sq_hasLift sq).exists_lift
    let y := f.app (op ⦋0⦌) x
    have hl : l.l.app (op ⦋0⦌) y = x := by
      have eq := congrArg SSet.yonedaEquiv l.fac_left
      simpa only [a, i, y, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using eq
    refine ⟨y, fun n b hb ↦ ?_⟩
    obtain ⟨g, hg⟩ := hx n (b ≫ l.l) (by
      change l.l.app _ (b.app _ (boundaryLastVertex n)) = x
      rw [hb, hl])
    exact ⟨g ≫ f, by rw [← Category.assoc, hg, Category.assoc, l.fac_right, Category.comp_id]⟩
  · rintro ⟨y, hy⟩
    let i := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
    have hInit : IsInitial (∂Δ[0] : SSet.{u}) :=
      (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso
        (Subcomplex.eqToIso SSet.boundary_zero.symm)
    let a : (∂Δ[0] : SSet.{u}) ⟶ X := hInit.to _
    let b : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    let sq : CommSq a i f b := ⟨hInit.hom_ext _ _⟩
    obtain ⟨l⟩ := ((lifts i (inferInstance : Mono i)).sq_hasLift sq).exists_lift
    let x := SSet.yonedaEquiv l.l
    have hl : f.app (op ⦋0⦌) x = y := by
      simpa only [x, b, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv l.fac_right
    refine ⟨x, fun n a' ha' ↦ ?_⟩
    obtain ⟨g, hg⟩ := hy n (a' ≫ f) (by
      change f.app _ (a'.app _ (boundaryLastVertex n)) = y
      rw [ha', hl])
    let sq' : CommSq a' (∂Δ[n + 1]).ι f g := ⟨hg.symm⟩
    obtain ⟨l'⟩ := ((lifts _ (inferInstance : Mono (∂Δ[n + 1]).ι)).sq_hasLift sq').exists_lift
    exact ⟨l'.l, l'.fac_left⟩

/-- It suffices to test preservation of representability on pullbacks of the actual
point overcategories along the given functor. -/
theorem preservesRepresentableRightFibrations_iff_pointOvercategories {C D : SSet.{u}}
    [D.Quasicategory] (F : C ⟶ D) :
    (∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') ↔
    ∀ y : D _⦋0⦌, IsRepresentableRightFibration
      (pullback.snd (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) F) := by
  constructor
  · intro H y
    exact H (IsPullback.of_hasPullback _ F) (isRepresentableRightFibration_pointOvercategory y)
  · intro H E' E t p' p pb h
    obtain ⟨hp, e, he⟩ := h
    refine ⟨(isRightFibration_iff_rightFibrations p').2
      ((LeanFormalizations.Quasicategories.rightFibrations).of_isPullback pb
        ((isRightFibration_iff_rightFibrations p).1 hp)), ?_⟩
    let a : (Δ[0] : SSet.{u}) ⟶ E := SSet.const e
    let q := simplicialOvercategoryProjection a
    let r := simplicialOvercategoryProjection (a ≫ p)
    let s := simplicialOvercategoryPostcomp a p
    have hs : s ≫ r = q ≫ p := simplicialOvercategoryChange_projection _ _ _ _
    have ht : trivialKanFibrations q :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection e).1 he
    have hu := trivialKanFibrations_pointOvercategoryPostcomp hp a
    let V := pullback q t
    let v : V ⟶ C := pullback.snd q t ≫ p'
    let w : V ⟶ pullback r F := pullback.lift (pullback.fst q t ≫ s) v (by
      dsimp only [v]
      rw [Category.assoc, hs, ← Category.assoc, pullback.condition, Category.assoc,
        Category.assoc, pb.w])
    have pb' : IsPullback w (pullback.fst q t) (pullback.fst r F) s := by
      have outer : IsPullback (w ≫ pullback.snd r F) (pullback.fst q t)
          F (s ≫ r) := by
        rw [show w ≫ pullback.snd r F = v from pullback.lift_snd _ _ _, hs]
        exact (IsPullback.of_hasPullback q t).flip.paste_horiz pb.flip
      exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback r F).flip
    have hw : trivialKanFibrations w := trivialKanFibrations.of_isPullback pb'.flip hu
    have hz : trivialKanFibrations (pullback.snd q t) :=
      trivialKanFibrations.pullback_snd q t ht
    have hR : ∃ z : (pullback r F) _⦋0⦌, IsFinal (pullback r F) z := by
      let test (b : (Δ[0] : SSet.{u}) ⟶ D) : Prop :=
        ∃ z : (pullback (simplicialOvercategoryProjection b) F) _⦋0⦌, IsFinal _ z
      exact (congrArg test (SSet.const_comp e p)).mpr (H _).2
    exact (exists_final_iff_of_trivialKanFibration hz).1
      ((exists_final_iff_of_trivialKanFibration hw).2 hR)

namespace IntervalCorrespondence

variable {C D : SSet.{u}} (M : IntervalCorrespondence C D) {F : C ⟶ D}

/-- The literal pullback of the Book point slice along the original functor. -/
abbrev rightComma (F : C ⟶ D) (d : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection d) F

/-- The actual slice of the correspondence at the target vertex, restricted to the
specified source. -/
abbrev mixedComma (d : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection (d ≫ M.targetInclusion)) M.sourceInclusion

private abbrev initialPoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private theorem sourceInclusion_projection :
    M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

private theorem targetInclusion_projection :
    M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

set_option allowUnsafeReducibility true in
attribute [local reducible] HigherToposTheory.simplicialJoinBifunctor
  HigherToposTheory.simplicialJoinInl HigherToposTheory.simplicialJoinInr

open LeanFormalizations.Quasicategories
  (simplicialJoinColor simplicialJoinColor_naturality
   simplicialJoinInl_color simplicialJoinInr_color
   isPullback_simplicialJoinInl_color isPullback_simplicialJoinInr_color
   stdSimplex_hom_ext_on_vertices lastOuterHornFinalEdge lastOuterHornFinalEdge_comp_inclusion
   suffixPointJoinBoundaryIso suffixPointJoinBoundaryIso_hom_ι)

private theorem join_map_to_interval_ext {A B : SSet.{u}} {f g : simplicialJoin A B ⟶ Δ[1]}
    (h₀ : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (h₁ : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro v
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialJoin A B := SSet.yonedaEquiv.symm v
  suffices a ≫ f = a ≫ g by
    simpa only [a, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using!
      congrArg SSet.yonedaEquiv this
  let i := stdSimplex.obj₀Equiv (SSet.yonedaEquiv (a ≫ simplicialJoinColor A B))
  have ha : a ≫ simplicialJoinColor A B = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with hi | hi
  · have p := isPullback_simplicialJoinInl_color A B
    have w : a ≫ simplicialJoinColor A B = 𝟙 _ ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [Category.id_comp, stdSimplex.δ_one_eq_const]
      simpa only [hi] using ha
    have hl : p.lift a (𝟙 _) w ≫ simplicialJoinInl A B = a := p.lift_fst _ _ _
    rw [← hl]
    simp only [Category.assoc, h₀]
  · have p := isPullback_simplicialJoinInr_color A B
    have w : a ≫ simplicialJoinColor A B = 𝟙 _ ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [Category.id_comp, stdSimplex.δ_zero_eq_const]
      simpa only [hi] using ha
    have hr : p.lift a (𝟙 _) w ≫ simplicialJoinInr A B = a := p.lift_fst _ _ _
    rw [← hr]
    simp only [Category.assoc, h₁]

private theorem intoInterval_eq_joinColor {A B : SSet.{u}} (g : simplicialJoin A B ⟶ Δ[1])
    (h₀ : simplicialJoinInl A B ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : simplicialJoinInr A B ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    g = simplicialJoinColor A B := by
  apply join_map_to_interval_ext
  · rw [h₀, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · rw [h₁, simplicialJoinInr_color, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private abbrev mixedExtension {T : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (x : T ⟶ M.mixedComma d) :=
  (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T
    (x ≫ pullback.fst _ _)).val

private theorem mixedExtension_color {T : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (x : T ⟶ M.mixedComma d) :
    mixedExtension M d x ≫ M.projection = simplicialJoinColor T Δ[0] := by
  apply intoInterval_eq_joinColor
  · rw [← Category.assoc, ← simplicialOvercategoryProjection_homEquiv, Category.assoc x,
      pullback.condition, Category.assoc, Category.assoc, sourceInclusion_projection, SSet.comp_const, SSet.comp_const]
  · rw [← Category.assoc, (simplicialOvercategoryHomEquiv _ _ _).property,
      Category.assoc, targetInclusion_projection, SSet.comp_const]

private theorem mixedExtension_naturality {T U : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (k : U ⟶ T) (x : T ⟶ M.mixedComma d) :
    mixedExtension M d (k ≫ x) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ mixedExtension M d x := by
  simpa only [mixedExtension, Category.assoc] using
    simplicialOvercategoryHomEquiv_naturality (d ≫ M.targetInclusion) k (x ≫ pullback.fst _ _)

private theorem mixedExtension_injective {T : SSet.{u}} [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) : Function.Injective (mixedExtension M (T := T) d) := by
  intro a b e
  have hab := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T).injective (Subtype.ext e)
  have : Mono (initialPoint.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono M.sourceInclusion :=
    mono_comp M.source (pullback.fst M.projection initialPoint)
  apply pullback.hom_ext hab
  apply (cancel_mono M.sourceInclusion).1
  have h := congrArg (· ≫ simplicialOvercategoryProjection (d ≫ M.targetInclusion)) hab
  simpa only [Category.assoc, pullback.condition] using h

private theorem exists_mixedExtension {T : SSet.{u}} [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) (a : simplicialJoin T Δ[0] ⟶ M.total)
    (h₁ : simplicialJoinInr T Δ[0] ≫ a = d ≫ M.targetInclusion)
    (h₀ : simplicialJoinInl T Δ[0] ≫ a ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x : T ⟶ M.mixedComma d, mixedExtension M d x = a := by
  let b := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T).symm ⟨a, h₁⟩
  let c : T ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift (simplicialJoinInl T Δ[0] ≫ a) (stdSimplex.isTerminalObj₀.from T)
      (by rw [Category.assoc, h₀, SSet.comp_const])
  refine ⟨pullback.lift b (c ≫ inv M.source) ?_, ?_⟩
  · rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change simplicialJoinInl T Δ[0] ≫ a = (c ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  · simp only [mixedExtension, pullback.lift_fst, b, Equiv.apply_symm_apply]

/-- The edge into the chosen target represented by a vertex of the actual mixed slice. -/
def mixedCommaEdge (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ M.total :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    mixedExtension M d (SSet.const z)

private theorem suffixJoin_boundary (n : ℕ) :
    (suffixPointJoinBoundaryIso.{u} n).hom ≫ (horn (n + 2) (Fin.last (n + 2))).ι =
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom := by
  exact suffixPointJoinBoundaryIso_hom_ι n

private theorem lastOuterHornFinalEdge_join (n : ℕ) :
    lastOuterHornFinalEdge.{u} n =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
        ((SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (suffixPointJoinBoundaryIso (0 + n)).hom := by
  have hv :
      (SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          (SSet.boundary (0 + n + 1)).ι =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (Fin.last (0 + n + 1))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  apply (cancel_mono (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  simp only [Category.assoc, suffixJoin_boundary,
    lastOuterHornFinalEdge_comp_inclusion]
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, hv, Category.id_comp, ← SSet.stdSimplex.map_id]
  erw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem mixedBoundary_edge {n : ℕ} (d : (Δ[0] : SSet.{u}) ⟶ D)
    (b : (∂Δ[0 + n + 1] : SSet.{u}) ⟶ M.mixedComma d) :
    lastOuterHornFinalEdge n ≫ (suffixPointJoinBoundaryIso (0 + n)).inv ≫ mixedExtension M d b =
      M.mixedCommaEdge d (b.app (op ⦋0⦌) (boundaryLastVertex (0 + n))) := by
  rw [lastOuterHornFinalEdge_join, mixedCommaEdge]
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← mixedExtension_naturality, SSet.const_comp]

/-- A Cartesian edge represented by a vertex in the mixed slice gives a final vertex
in that total simplicial set when the specified source is the strict fiber. -/
theorem isFinal_mixedComma_of_isCartesianEdge [IsIso M.source] (d : (Δ[0] : SSet.{u}) ⟶ D)
    (z : (M.mixedComma d) _⦋0⦌)
    (hz : IsCartesianEdge M.projection (M.mixedCommaEdge d z)) : IsFinal (M.mixedComma d) z := by
  intro n
  rw [← Nat.zero_add n]
  intro b hb
  let e := suffixPointJoinBoundaryIso.{u} (0 + n)
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (0 + n + 1) 0
  let g := E.inv ≫ simplicialJoinColor (Δ[0 + n + 1] : SSet.{u}) Δ[0]
  let a := e.inv ≫ mixedExtension M d b
  have w : a ≫ M.projection = (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g := by
    dsimp only [a, g]
    apply (cancel_epi e.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, mixedExtension_color]
    rw [← Category.assoc e.hom, suffixJoin_boundary,
      Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinColor_naturality]
  have hEdge : lastOuterHornFinalEdge n ≫ a = M.mixedCommaEdge d z := by
    dsimp only [a]
    rw [mixedBoundary_edge, hb]
  let sq : CommSq a (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι M.projection g := ⟨w⟩
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hz n sq hEdge).exists_lift
  let L := E.hom ≫ l.l
  have hL : simplicialJoinBifunctor.map ((boundary (0 + n + 1)).ι ×ₘ 𝟙 _) ≫ L =
      mixedExtension M d b := by
    dsimp only [L]
    erw [← Category.assoc, ← suffixJoin_boundary,
      Category.assoc, l.fac_left]
    exact Iso.hom_inv_id_assoc e _
  have h₁ : simplicialJoinInr _ _ ≫ L = d ≫ M.targetInclusion := by
    have h := congrArg (simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫ ·) hL
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h
    exact h.trans (simplicialOvercategoryHomEquiv _ _ _).property
  have h₀ : simplicialJoinInl _ _ ≫ L ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [L]
    rw [Category.assoc, l.fac_right]
    dsimp only [g]
    erw [Iso.hom_inv_id_assoc, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const]
  obtain ⟨l', hl'⟩ := exists_mixedExtension M d L h₁ h₀
  exact ⟨l', mixedExtension_injective M d (by rw [mixedExtension_naturality, hl', hL])⟩

/-- The edge represented by a mixed cone lies over the nondegenerate interval edge. -/
theorem mixedCommaEdge_over (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    M.mixedCommaEdge d z ≫ M.projection = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [mixedCommaEdge, Category.assoc, mixedExtension_color,
    LeanFormalizations.Quasicategories.simplicialJoinColor_eq,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    ← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id,
    Category.id_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv_hom_id

private theorem joinPoint_inr (n : ℕ) :
    simplicialJoinInr (Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso (0 + n + 1) 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫
        stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
          (Fin.last (0 + n + 2)) (Fin.le_last _)) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _
  rw [← Functor.map_comp]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem mixedBoundary_target (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ lastOuterHornFinalEdge.{u} n ≫
        (suffixPointJoinBoundaryIso (0 + n)).inv =
      simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  rw [lastOuterHornFinalEdge_join]
  simp only [Category.assoc]
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), h,
    ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]),
    simplicialJoinInr_naturality, Category.id_comp]
  exact ((Category.assoc _ _ _).trans
    (congrArg (simplicialJoinInr (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] ≫ ·)
      (suffixPointJoinBoundaryIso (0 + n)).hom_inv_id)).trans (Category.comp_id _)

private theorem mixedCommaEdge_target (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ M.mixedCommaEdge d z = d ≫ M.targetInclusion := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  rw [mixedCommaEdge, ← Category.assoc, h]
  exact (simplicialOvercategoryHomEquiv _ _ _).property

private theorem baseOfMixedHorn {n : ℕ}
    (g : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h : stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
          (Fin.last (0 + n + 2)) (Fin.le_last _)) ≫ g = 𝟙 _) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso (0 + n + 1) 0).hom ≫ g =
      simplicialJoinColor (Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
  apply intoInterval_eq_joinColor
  · let b := stdSimplex.preimage g
    have hb : stdSimplex.map b = g := stdSimplex.map_preimage g
    have he := h
    rw [← hb, ← Functor.map_comp, ← stdSimplex.map_id] at he
    have hpen : b.toOrderHom (Fin.last (0 + n + 1)).castSucc = 0 := by
      have eq := stdSimplex.map_injective he
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ ↦ k.toOrderHom 0) eq
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, ← hb, ← Functor.map_comp]
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[0 + n + 1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.map (SimplexCategory.const ⦋0 + n + 1⦌ ⦋1⦌ 0) := by
      rw [show SimplexCategory.const ⦋0 + n + 1⦌ ⦋1⦌ 0 =
          SimplexCategory.const ⦋0 + n + 1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) by
            ext i
            rfl, Functor.map_comp]
      change _ = stdSimplex.map _ ≫ stdSimplex.δ (1 : Fin 2)
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hc]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0 + n + 1⦌) (Y := ⦋1⦌))
    ext j : 3
    change b.toOrderHom ((AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom j) = 0
    apply le_antisymm _ (Fin.zero_le _)
    have hj : (AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom j ≤
        (Fin.last (0 + n + 1)).castSucc := by
      rw [AugmentedSimplexCategory.inl'_eval]
      exact Fin.le_last j
    exact (b.toOrderHom.monotone hj).trans_eq hpen
  · rw [← Category.assoc, joinPoint_inr, Category.assoc, h, Category.comp_id,
      stdSimplex.δ_zero_eq_const]

/-- A final vertex of the mixed slice detects the Cartesian property of the actual
edge it represents. The source is identified with the strict initial fiber. -/
theorem isCartesianEdge_mixedCommaEdge_of_isFinal [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) (z : (M.mixedComma d) _⦋0⦌)
    (hz : IsFinal (M.mixedComma d) z) :
    IsCartesianEdge M.projection (M.mixedCommaEdge d z) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n a g sq he
  let e := suffixPointJoinBoundaryIso.{u} (0 + n)
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (0 + n + 1) 0
  have hBase : stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
        (Fin.last (0 + n + 2)) (Fin.le_last _)) ≫ g = 𝟙 _ := by
    rw [← lastOuterHornFinalEdge_comp_inclusion, Category.assoc, ← sq.w,
      ← Category.assoc, he, mixedCommaEdge_over]
  have hColor := baseOfMixedHorn g hBase
  have ha : (e.hom ≫ a) ≫ M.projection =
      simplicialJoinColor (∂Δ[0 + n + 1] : SSet.{u}) Δ[0] := by
    rw [Category.assoc, sq.w, ← Category.assoc, suffixJoin_boundary,
      Category.assoc, hColor, simplicialJoinColor_naturality]
  obtain ⟨b, hb⟩ := exists_mixedExtension M d (e.hom ≫ a) (by
    rw [← mixedBoundary_target n, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, he,
      mixedCommaEdge_target]) (by
    rw [ha, simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hVertex : b.app (op ⦋0⦌) (boundaryLastVertex (0 + n)) = z := by
    have hEdge := mixedBoundary_edge M d b
    rw [hb, Iso.inv_hom_id_assoc, he] at hEdge
    unfold mixedCommaEdge at hEdge
    have hh := (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv).1 hEdge
    have hv := mixedExtension_injective M d hh
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hv.symm
  obtain ⟨L, hL⟩ := hz (0 + n) b hVertex
  refine CommSq.HasLift.mk' ⟨E.inv ≫ mixedExtension M d L, ?_, ?_⟩
  · apply (cancel_epi e.hom).1
    rw [← Category.assoc, ← Category.assoc, suffixJoin_boundary,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← mixedExtension_naturality, hL, hb]
  · apply (cancel_epi E.hom).1
    rw [← Category.assoc, Iso.hom_inv_id_assoc, mixedExtension_color, hColor]

/-- Every edge over the interval with the given target is represented by a vertex
of the mixed slice when the source is the strict initial fiber. -/
theorem exists_mixedCommaEdge [IsIso M.source] (d : (Δ[0] : SSet.{u}) ⟶ D)
    (e : (Δ[1] : SSet.{u}) ⟶ M.total) (he : e ≫ M.projection = 𝟙 _)
    (ht : stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion) :
    ∃ z : (M.mixedComma d) _⦋0⦌, M.mixedCommaEdge d z = e := by
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have h₀ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ E.hom = stdSimplex.δ (1 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  have h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ E.hom = stdSimplex.δ (0 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{u}.map (X := ⦋0⦌) (Y := ⦋1⦌))
    ext i
    fin_cases i
    rfl
  obtain ⟨z, hz⟩ := exists_mixedExtension M d (E.hom ≫ e) (by
    rw [← Category.assoc, h₁, ht]) (by
    rw [Category.assoc E.hom, he, Category.comp_id, h₀, stdSimplex.δ_one_eq_const])
  refine ⟨SSet.yonedaEquiv z, ?_⟩
  rw [mixedCommaEdge, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hz]
  exact E.inv_hom_id_assoc e

/-- A Cartesian lift to the given point is equivalent to a final vertex in the
actual mixed slice with the strict initial fiber as source. -/
theorem exists_cartesianLift_iff_exists_final_mixedComma [IsIso M.source]
    (d : (Δ[0] : SSet.{u}) ⟶ D) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ M.total, e ≫ M.projection = 𝟙 _ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion ∧ IsCartesianEdge M.projection e) ↔
    ∃ z : (M.mixedComma d) _⦋0⦌, IsFinal (M.mixedComma d) z := by
  constructor
  · rintro ⟨e, he, ht, hc⟩
    obtain ⟨z, rfl⟩ := exists_mixedCommaEdge M d e he ht
    exact ⟨z, isFinal_mixedComma_of_isCartesianEdge M d z hc⟩
  · rintro ⟨z, hz⟩
    exact ⟨M.mixedCommaEdge d z, mixedCommaEdge_over M d z, mixedCommaEdge_target M d z,
      isCartesianEdge_mixedCommaEdge_of_isFinal M d z hz⟩

private theorem exists_final_iff_of_categoricalEquivalences {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    (∃ x : X _⦋0⦌, IsFinal X x) ↔ ∃ y : Y _⦋0⦌, IsFinal Y y := by
  obtain ⟨P, _, _, r, t, _, _, hr, ht⟩ := hf.exists_brownFactorization
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at hr ht
  exact (exists_final_iff_of_trivialKanFibration hr).symm.trans
    (exists_final_iff_of_trivialKanFibration ht)

private theorem exists_final_pullback_iff_of_categoricalEquivalences
    {C C' D D' E E' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    [D.Quasicategory] [D'.Quasicategory]
    {g : C ⟶ D} {g' : C' ⟶ D'} {p : E ⟶ D} {p' : E' ⟶ D'}
    {c : C ⟶ C'} {d : D ⟶ D'} {e : E ⟶ E'}
    (hp : IsRightFibration p) (hp' : IsRightFibration p')
    (hc : categoricalEquivalences c) (hd : categoricalEquivalences d)
    (he : categoricalEquivalences e) (hg : g ≫ d = c ≫ g')
    (h : p ≫ d = e ≫ p') :
    (∃ x : (pullback p g) _⦋0⦌, IsFinal (pullback p g) x) ↔
      ∃ y : (pullback p' g') _⦋0⦌, IsFinal (pullback p' g') y := by
  let b := (IsPullback.of_hasPullback p g).flip
  let b' := (IsPullback.of_hasPullback p' g').flip
  have hq := quasicategoryIsofibrations_of_isRightFibration hp
  have hq' := quasicategoryIsofibrations_of_isRightFibration hp'
  let : (pullback p g).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback b.flip hq).1
  let : (pullback p' g').Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback b'.flip hq').1
  let m := pullback.map p g p' g' e c d h hg
  exact exists_final_iff_of_categoricalEquivalences
    (categoricalEquivalences_of_pullbackMap b b' hq hq' hg h hc hd he
      (m := m) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _))

private theorem isRightFibration_fixedTargetSource {X : SSet.{u}} [X.Quasicategory]
    (d : Δ[0] ⟶ X) : IsRightFibration (fixedTargetSource d) := by
  rw [isRightFibration_iff_rightFibrations]
  let e : Arrow.mk (fatOvercategoryProjection d) ≅ Arrow.mk (fixedTargetSource d) :=
    Arrow.isoMk (fatOvercategoryFixedTargetIso d) (Iso.refl _) (by
      change (fatOvercategoryFixedTargetIso d).hom ≫ fixedTargetSource d =
        fatOvercategoryProjection d ≫ 𝟙 X
      exact (fatOvercategoryFixedTargetIso_hom_source d).trans (Category.comp_id _).symm)
  exact (LeanFormalizations.Quasicategories.rightFibrations.arrow_mk_iso_iff e).1
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection d))

private theorem exists_final_fixedTarget_pullback_iff {X K : SSet.{u}} [X.Quasicategory] [K.Quasicategory]
    (d : Δ[0] ⟶ X) (f : K ⟶ X) :
    (∃ x : (pullback (simplicialOvercategoryProjection d) f) _⦋0⦌, IsFinal _ x) ↔
      ∃ x : (pullback (fixedTargetSource d) f) _⦋0⦌, IsFinal _ x := by
  -- Both pullbacks are formed over the same diagram in the original base.
  have hp := isRightFibration_simplicialOvercategoryProjection d
  have hp' := isRightFibration_fixedTargetSource d
  exact exists_final_pullback_iff_of_categoricalEquivalences hp hp'
    (categoricalEquivalences.id_mem K) (categoricalEquivalences.id_mem X)
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber d)
    (by simp : f ≫ 𝟙 X = 𝟙 K ≫ f)
    (by rw [Category.comp_id]; exact (overcategoryToFixedTargetArrowFiber_source d).symm)

private theorem exists_final_mixedComma_iff_rightComma
    [C.Quasicategory] [IsIso M.target] [M.total.Quasicategory] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion)) (d : Δ[0] ⟶ D)
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    (∃ x : (M.mixedComma d) _⦋0⦌, IsFinal _ x) ↔
      ∃ x : (rightComma F d) _⦋0⦌, IsFinal _ x :=
  (exists_final_fixedTarget_pullback_iff (d ≫ M.targetInclusion) M.sourceInclusion).trans
    ((exists_final_iff_of_trivialKanFibration (trivialKanFibrations_rawCommaToMixed M H d hH)).symm.trans
      ((exists_final_iff_of_trivialKanFibration (trivialKanFibrations_rawCommaToRight M H d)).trans
        (exists_final_fixedTarget_pullback_iff d F).symm))

/-- **HTT Lemma 5.2.4.1.** In a correspondence with its two strict endpoint
fibers, the pullback of a point slice along the associated left functor is
representable exactly when the interval edge has a Cartesian lift to that point. -/
theorem exists_cartesianLift_iff_rightComma_representable
    [IsIso M.source] [IsIso M.target] [M.total.Quasicategory] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom))
    (d : (Δ[0] : SSet.{u}) ⟶ D) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ M.total, e ≫ M.projection = 𝟙 _ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = d ≫ M.targetInclusion ∧ IsCartesianEdge M.projection e) ↔
    IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) := by
  let : InnerFibration M.projection := innerFibration_projection M
  have hInner : InnerFibration (M.source ≫ pullback.snd M.projection (SSet.const
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
    rw [innerFibration_iff]
    exact innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _) (mem_innerFibrations _)
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration
    (M.source ≫ pullback.snd M.projection (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
  exact ((exists_cartesianLift_iff_exists_final_mixedComma M d).trans
    (exists_final_mixedComma_iff_rightComma M H d hH)).trans
      ⟨fun hz ↦ ⟨(isRightFibration_iff_rightFibrations _).2
        (LeanFormalizations.Quasicategories.rightFibrations.pullback_snd _ F
          ((isRightFibration_iff_rightFibrations _).1
            (isRightFibration_simplicialOvercategoryProjection d))), hz⟩, And.right⟩

/-- In a correspondence with its two strict endpoint fibers, Cartesian lifting
is equivalent to preservation of representability along the associated left functor. -/
theorem isCartesianFibration_iff_preservesRepresentableRightFibrations
    [IsIso M.source] [IsIso M.target] [InnerFibration M.projection] [D.Quasicategory]
    (H : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    IsCartesianFibration M.projection ↔
      ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
        IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' := by
  let : M.total.Quasicategory := SSet.quasicategory_of_innerFibration M.projection
  rw [preservesRepresentableRightFibrations_iff_pointOvercategories F]
  constructor
  · intro h y
    let d : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
    apply (exists_cartesianLift_iff_rightComma_representable M H hH d).1
    obtain ⟨e, ht, hb, hc⟩ := h.2 (𝟙 Δ[1]) (d ≫ M.targetInclusion) (by
      rw [Category.comp_id, Category.assoc, targetInclusion_projection, SSet.comp_const,
        stdSimplex.δ_zero_eq_const])
    exact ⟨e, hb, ht, hc⟩
  · intro h
    refine ⟨inferInstance, fun f y hy ↦ ?_⟩
    rcases stdSimplex_one_edge_cases f with hdeg | rfl
    · refine ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, isPCartesianEdge_const _ _⟩
      · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy]
        have hh : stdSimplex.δ (0 : Fin 2) ≫ f =
            (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) :
              (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
        exact ((congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) hh).trans
          (SSet.comp_const _ _)).symm.trans (stdSimplex_edge_eq_of_apply_eq f hdeg).symm
    · rw [Category.comp_id, stdSimplex.δ_zero_eq_const] at hy
      let a : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber M.projection 1 :=
        pullback.lift y (𝟙 _) (hy.trans (Category.id_comp _).symm)
      let d := a ≫ inv M.target
      have hd : d ≫ M.targetInclusion = y := by
        change (a ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = y
        rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
      have hh : IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection d) F) := by
        have hdc : d = SSet.const (SSet.yonedaEquiv d) := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        let test (z : (Δ[0] : SSet.{u}) ⟶ D) : Prop :=
          IsRepresentableRightFibration (pullback.snd (simplicialOvercategoryProjection z) F)
        exact (congrArg test hdc).mpr (h _)
      obtain ⟨e, he, ht, hc⟩ := (exists_cartesianLift_iff_rightComma_representable M H hH d).2 hh
      exact ⟨e, ht.trans hd, he, hc⟩

/-- When the exact associated left functor is presented by a correspondence with
strict endpoint fibers, preservation of representability supplies a right adjoint
in the Book's interval-correspondence sense. -/
theorem exists_rightAdjoint_of_preservesRepresentableRightFibrations
    [C.Quasicategory] [D.Quasicategory] [IsIso M.source] [IsIso M.target]
    [InnerFibration M.projection] (hF : M.IsAssociatedLeft F)
    (h : ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨H, hH⟩ := hF
  have hCart := (isCartesianFibration_iff_preservesRepresentableRightFibrations M H hH).2 h
  obtain ⟨G, hG⟩ := M.exists_isAssociatedRight_of_isIso_source hCart
  have hLeft : M.IsAssociatedLeft F := ⟨H, hH⟩
  have hc := isCocartesianFibration_of_associatedLeft M hLeft
  exact ⟨G, ⟨M, inferInstance, inferInstance, hCart, hc⟩, hLeft, hG⟩

/-- A Book adjunction preserves representability under literal pullback along its
left adjoint. The endpoint equivalences act on the actual point-slice pullbacks. -/
theorem preservesRepresentableRightFibrations_of_leftAdjoint {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint F G) :
    ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' := by
  obtain ⟨A, ⟨H, hH⟩, _⟩ := h
  let M := A.toIntervalCorrespondence
  let : C.Quasicategory := A.sourceQuasicategory
  let : D.Quasicategory := A.targetQuasicategory
  let : InnerFibration M.projection := A.cartesian.1
  let : M.total.Quasicategory := SSet.quasicategory_of_innerFibration M.projection
  let C₀ := correspondenceFiber M.projection 0
  let D₁ := correspondenceFiber M.projection 1
  let : C₀.Quasicategory := (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback M.projection _) A.cartesian.quasicategoryIsofibrations).1
  let : D₁.Quasicategory := (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback M.projection _) A.cartesian.quasicategoryIsofibrations).1
  let N : IntervalCorrespondence C D₁ :=
    { total := M.total
      projection := M.projection
      source := M.source
      target := 𝟙 D₁
      sourceEquivalence := M.sourceEquivalence
      targetEquivalence := categoricalEquivalences.id_mem _ }
  let N₀ : IntervalCorrespondence C₀ D₁ :=
    { total := M.total
      projection := M.projection
      source := 𝟙 C₀
      target := 𝟙 D₁
      sourceEquivalence := categoricalEquivalences.id_mem _
      targetEquivalence := categoricalEquivalences.id_mem _ }
  let : IsIso N.target := inferInstanceAs (IsIso (𝟙 D₁))
  let : IsIso N₀.source := inferInstanceAs (IsIso (𝟙 C₀))
  let H₁ : N.Cylinder N.sourceInclusion ((F ≫ M.target) ≫ N.targetInclusion) :=
    ⟨H.hom, H.over, H.atSource, H.atTarget.trans (by
      change F ≫ M.target ≫ pullback.fst _ _ =
        (F ≫ M.target) ≫ (𝟙 D₁ ≫ pullback.fst _ _)
      rw [Category.id_comp, Category.assoc])⟩
  apply (preservesRepresentableRightFibrations_iff_pointOvercategories F).2
  intro y
  let d : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let a := d ≫ M.target
  let b := a ≫ N.targetInclusion
  have hs : N.sourceInclusion = M.source ≫ N₀.sourceInclusion := by
    change M.source ≫ pullback.fst _ _ = M.source ≫ 𝟙 C₀ ≫ pullback.fst _ _
    rw [Category.id_comp]
  have hzero : ∃ z : (N₀.mixedComma a) _⦋0⦌, IsFinal (N₀.mixedComma a) z := by
    apply (exists_cartesianLift_iff_exists_final_mixedComma N₀ a).1
    obtain ⟨e, ht, hb, hc⟩ := A.cartesian.2 (𝟙 Δ[1]) (a ≫ N₀.targetInclusion) (by
      rw [Category.comp_id, Category.assoc, targetInclusion_projection, SSet.comp_const,
        stdSimplex.δ_zero_eq_const])
    exact ⟨e, hb, ht, hc⟩
  have hsource : ∃ z : (N.mixedComma a) _⦋0⦌, IsFinal (N.mixedComma a) z := by
    have hr := isRightFibration_simplicialOvercategoryProjection b
    apply (exists_final_pullback_iff_of_categoricalEquivalences hr hr M.sourceEquivalence
      (categoricalEquivalences.id_mem M.total) (categoricalEquivalences.id_mem _)
      (g := N.sourceInclusion) (g' := N₀.sourceInclusion)
      ((Category.comp_id _).trans hs) ((Category.comp_id _).trans (Category.id_comp _).symm)).2
    exact hzero
  have hright : ∃ z : (rightComma (F ≫ M.target) a) _⦋0⦌,
      IsFinal (rightComma (F ≫ M.target) a) z :=
    (exists_final_mixedComma_iff_rightComma N H₁ a hH).1 hsource
  have hp := isRightFibration_simplicialOvercategoryProjection d
  have hp' := isRightFibration_simplicialOvercategoryProjection a
  refine ⟨(isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.pullback_snd _ F
      ((isRightFibration_iff_rightFibrations _).1 hp)), ?_⟩
  exact (exists_final_pullback_iff_of_categoricalEquivalences hp hp' (categoricalEquivalences.id_mem C)
    M.targetEquivalence (categoricalEquivalences_simplicialOvercategoryPostcomp d M.target
      M.targetEquivalence) (by simp) (simplicialOvercategoryChange_projection _ _ _ _).symm).2 hright

/-- The canonical coCartesian interval has strict endpoints and presents the given
functor by its associated left cylinder. -/
theorem exists_strictAssociatedLeft [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    ∃ M : IntervalCorrespondence C D, IsIso M.source ∧ IsIso M.target ∧
      InnerFibration M.projection ∧ M.IsAssociatedLeft F :=
  ⟨cocartesianIntervalCorrespondence F, inferInstance, inferInstance, inferInstance,
    cocartesianIntervalCorrespondence_isAssociatedLeft F⟩

/-- Preservation of representable right fibrations by literal pullback along the
original functor implies the existence of a right adjoint. -/
theorem exists_rightAdjoint_of_pullback_preservesRepresentability
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (h : ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
      IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p') :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨M, hS, hT, hp, hF⟩ := exists_strictAssociatedLeft F
  exact exists_rightAdjoint_of_preservesRepresentableRightFibrations M hF h

end IntervalCorrespondence

/-- **HTT Proposition 5.2.4.2.** A functor has a right adjoint in the Book's
interval-correspondence sense exactly when its literal pullbacks preserve
representable right fibrations. -/
theorem exists_rightAdjoint_iff_pullback_preservesRepresentability
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
      ∀ ⦃E' E : SSet.{u}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ C⦄ ⦃p : E ⟶ D⦄,
        IsPullback t p' p F → IsRepresentableRightFibration p → IsRepresentableRightFibration p' :=
  ⟨fun ⟨_, h⟩ ↦ IntervalCorrespondence.preservesRepresentableRightFibrations_of_leftAdjoint h,
    IntervalCorrespondence.exists_rightAdjoint_of_pullback_preservesRepresentability F⟩

end

end HigherToposTheory
