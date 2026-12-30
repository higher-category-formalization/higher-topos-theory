module

public import HigherToposTheory.Chapter4.OvercategoryFiberSections
public import HigherToposTheory.Chapter5.DiagramSliceConeComparison
import HigherToposTheory.Chapter2.CartesianOvercategories
public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Fixed-apex fibers of diagram cone comparisons

The comparison over the original apex restricts to the actual change of ambient
category followed by transport along the chosen homotopy of diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

universe v

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

variable {C D K : SSet.{v}} {p : K ⟶ C} {d : K ⟶ D}
  (F : C ⟶ D) {h : SSet.Homotopy (p ≫ F) d}

/-- Pulling a cone over the original source and then fixing its apex gives the strict
fixed-apex cone fiber at the image of the apex. -/
def coneComparisonTargetFiberIso (x : C _⦋0⦌) :
    pullback (pullback.snd (simplicialOvercategoryProjection d) F) (SSet.const x : Δ[0] ⟶ C) ≅
      simplicialOvercategoryFiber d (SSet.const (F.app (op ⦋0⦌) x)) :=
  pullbackLeftPullbackSndIso (simplicialOvercategoryProjection d) F (SSet.const x) ≪≫
    pullback.congrHom rfl (SSet.const_comp x F)

theorem coneComparisonTargetFiberIso_fst (x : C _⦋0⦌) :
    (coneComparisonTargetFiberIso (d := d) F x).hom ≫
      pullback.fst (simplicialOvercategoryProjection d)
        (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D) =
      pullback.fst _ (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ≫
        pullback.fst (simplicialOvercategoryProjection d) F := by
  have hfst {a b : (Δ[0] : SSet.{v}) ⟶ D} (hab : a = b) :
      (pullback.congrHom (rfl : simplicialOvercategoryProjection d = _) hab).hom ≫
        pullback.fst (simplicialOvercategoryProjection d) b =
          pullback.fst (simplicialOvercategoryProjection d) a := by
    subst b
    simp
  rw [coneComparisonTargetFiberIso, Iso.trans_hom, Category.assoc, hfst,
    pullbackLeftPullbackSndIso_hom_fst]

/-- The fixed-apex fiber of the actual cone comparison applies the functor, then
postcomposes with the cylinder, at the image of the apex. -/
theorem Postcomposition.coneComparison_fiber (t : Postcomposition h) (x : C _⦋0⦌) :
    vertexFiberMap _ _ (t.coneComparison F).left (t.coneComparison F).w (SSet.const x : Δ[0] ⟶ C) ≫
      (coneComparisonTargetFiberIso (d := d) F x).hom =
      overcategoryApexFiberChange p x (𝟙 K) F (Category.id_comp (p ≫ F)) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (SSet.const (F.app (op ⦋0⦌) x)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, coneComparisonTargetFiberIso_fst]
    change (pullback.lift
      (pullback.fst (simplicialOvercategoryProjection p) (SSet.const x) ≫ (t.coneComparison F).left)
      _ _) ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst_assoc, Category.assoc, t.coneComparison_left_fst]
    conv_rhs => rw [Category.assoc, vertexFiberMap, pullback.lift_fst, ← Category.assoc,
      overcategoryApexFiberChange, fibreMapOfSquare_fst, Category.assoc]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

open IntervalCorrespondence (intervalFace)

private theorem vertexFiberMap_restrict {C K L : SSet.{v}} {p : K ⟶ C} {q : L ⟶ C}
    (i : L ⟶ K) (hi : i ≫ p = q) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    vertexFiberMap _ _ (simplicialOvercategoryRestrict i hi)
      (simplicialOvercategoryRestrict_projection i hi) x = simplicialOvercategoryFiberRestrict i hi x := by
  apply pullback.hom_ext
  · rw [simplicialOvercategoryFiberRestrict_fst]
    exact pullback.lift_fst _ _ _
  · rw [simplicialOvercategoryFiberRestrict_snd]
    exact pullback.lift_snd _ _ _

private theorem vertexFiberMap_congr {X Y C : SSet.{v}} {p : X ⟶ C} {q : Y ⟶ C}
    {f g : X ⟶ Y} (e : f = g) (hf : f ≫ q = p) (hg : g ≫ q = p) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    vertexFiberMap p q f hf x = vertexFiberMap p q g hg x := by
  subst g
  rfl

section CylinderSpan

variable {C K : SSet.{v}} {p q : K ⟶ C} {h : SSet.Homotopy p q}

/-- The strict fixed-apex map is the span of the two restrictions of the same cylinder,
with the source restriction inverted in the Kan homotopy category. -/
theorem Postcomposition.fixedApex_cylinderSpan [C.Quasicategory]
    (t : Postcomposition h) (x : C _⦋0⦌) :
    let A := kanOvercategoryApexFiber p x
    let B := kanOvercategoryApexFiber q x
    let E := kanOvercategoryApexFiber h.h x
    let r₀ := classOf (X := E) (Y := A) (simplicialOvercategoryFiberRestrict (intervalFace K 0) h.h₀ (SSet.const x))
    let r₁ := classOf (X := E) (Y := B) (simplicialOvercategoryFiberRestrict (intervalFace K 1) h.h₁ (SSet.const x))
    ∃ _ : IsIso r₀,
      classOf (X := A) (Y := B)
        (vertexFiberMap _ _ t.functor t.functor_projection (SSet.const x : Δ[0] ⟶ C)) = inv r₀ ≫ r₁ := by
  intro A B E r₀ r₁
  let s := vertexFiberMap (simplicialOvercategoryProjection p) (simplicialOvercategoryProjection h.h)
    t.sectionMap t.sectionMap_projection (SSet.const x : Δ[0] ⟶ C)
  let r := simplicialOvercategoryRestrict (intervalFace K 0) h.h₀
  have hr := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (intervalFace K 0) (leftAnodyneExtensions_initialCylinderEndpoint K) h.h₀
  let P := simplicialOvercategoryProjection h.h
  let Q := simplicialOvercategoryProjection p
  let R := simplicialOvercategoryProjection q
  let v : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let r' := simplicialOvercategoryRestrict (intervalFace K 1) h.h₁
  have hrproj : r ≫ Q = P := simplicialOvercategoryRestrict_projection (intervalFace K 0) h.h₀
  have hr'proj : r' ≫ R = P := simplicialOvercategoryRestrict_projection (intervalFace K 1) h.h₁
  let m := vertexFiberMap P Q r hrproj v
  let n := vertexFiberMap P R r' hr'proj v
  have hm : r₀ = classOf (X := E) (Y := A) m :=
    congrArg (classOf (X := E) (Y := A)) (vertexFiberMap_restrict (intervalFace K 0) h.h₀ v).symm
  have hn : r₁ = classOf (X := E) (Y := B) n :=
    congrArg (classOf (X := E) (Y := B)) (vertexFiberMap_restrict (intervalFace K 1) h.h₁ v).symm
  have hpb : IsPullback (pullback.fst P v) m r (pullback.fst Q v) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    change IsPullback (pullback.fst P v) ((pullback.lift _ (pullback.snd P v) _) ≫ pullback.snd Q v) (r ≫ Q) v
    rw [pullback.lift_snd, hrproj]
    exact IsPullback.of_hasPullback _ _
  have hp : (monomorphisms SSet.{v}).rlp m := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations.of_isPullback hpb hr
  have hIso : IsIso r₀ := by
    rw [hm]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := E) (Y := A) m).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms m hp)
  refine ⟨hIso, ?_⟩
  have hcomp : s ≫ m = 𝟙 _ := by
    have hsproj : t.sectionMap ≫ P = Q := t.sectionMap_projection
    have hsr : (t.sectionMap ≫ r) ≫ Q = Q := by rw [Category.assoc, hrproj, hsproj]
    calc
      s ≫ m = vertexFiberMap Q Q (t.sectionMap ≫ r) hsr v :=
        vertexFiberMap_comp Q P Q t.sectionMap r hsproj hrproj v
      _ = vertexFiberMap Q Q (𝟙 _) (Category.id_comp Q) v :=
        vertexFiberMap_congr t.section_source hsr (Category.id_comp Q) v
      _ = 𝟙 _ := vertexFiberMap_id Q v
  have hs : classOf (X := A) (Y := E) s ≫ r₀ = 𝟙 A := by
    rw [hm, ← classOf_comp (Y := E), hcomp, classOf_id]
  have hs' : classOf (X := A) (Y := E) s = inv r₀ := by
    rw [← cancel_mono r₀, hs, IsIso.inv_hom_id]
  rw [← hs', hn, ← classOf_comp (Y := E)]
  congr 1
  have hsproj : t.sectionMap ≫ P = Q := t.sectionMap_projection
  have hsr : (t.sectionMap ≫ r') ≫ R = Q := by rw [Category.assoc, hr'proj, hsproj]
  change vertexFiberMap Q R t.functor t.functor_projection v = s ≫ n
  exact (vertexFiberMap_congr t.functor_eq t.functor_projection hsr v).trans
    (vertexFiberMap_comp Q P R t.sectionMap r' hsproj hr'proj v).symm

end CylinderSpan

end

end HigherToposTheory.DiagramSliceAdjunction
