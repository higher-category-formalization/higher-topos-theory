module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import HigherToposTheory.Chapter4.RightFibrationConeComparison
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter1.CoherentRealizationJoin
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality
import all HigherToposTheory.Chapter2.RelativeRightConeBaseChange
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.StraighteningPointIso
import Mathlib.Tactic.TFAE
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Representable right fibrations

[HTT Proposition 4.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318)
(April 9, 2017, printed pp. 300–301). A presheaf in the actual spaces
quasicategory classifies a right fibration by equivalence with its pointed
pullback over the original base.

The overcategory span on strict fibers gives the finality test. Coherent
straightening identifies the comparison with the enriched presheaf action
at the class of the chosen vertex. The contravariant equivalence uses the
Book's relative cone criterion.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {X C : SSet.{u}}

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

/-- The map from the chosen vertex, regarded as a map over the original base. -/
def rightFibrationPointInclusion (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶ Over.mk p :=
  Over.homMk (SSet.const x) rfl

/-- In the slice span for the chosen vertex, the fiber map from the overcategory
of that vertex in the total space to the strict fiber of the original map. -/
abbrev rightFibrationSliceFiberMap (p : X ⟶ C) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  vertexFiberMap _ p (leftJoinExtensionsProjection (SSet.const x)) rfl (SSet.const d)

/-- In the same slice span, the fiber map obtained by applying the original
map to cones. Its target is the right mapping space to the image vertex. -/
abbrev rightFibrationSlicePostcompFiberMap (p : X ⟶ C) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  vertexFiberMap _ _ (leftJoinExtensionsPostcomp (SSet.const x) p)
    (leftJoinExtensionsPostcomp_projection _ _) (SSet.const d)

/-- The left leg of the overcategory span is a trivial Kan fibration on
the strict fiber over every base vertex. -/
theorem rlp_rightFibrationSlicePostcompFiberMap (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) (d : C _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightFibrationSlicePostcompFiberMap p x d) := by
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_vertexFiberMap _ _ _ (leftJoinExtensionsPostcomp_projection _ _)
      (SSet.const d))
    (rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hp (SSet.const x))

/-- The right leg of the overcategory span is a trivial Kan fibration on all
strict vertex fibers exactly when the original vertex is final. -/
theorem isFinal_iff_rlp_rightFibrationSliceFiberMap [X.Quasicategory]
    (p : X ⟶ C) (x : X _⦋0⦌) :
    IsFinal X x ↔ ∀ d, (monomorphisms SSet.{u}).rlp (rightFibrationSliceFiberMap p x d) := by
  let q := leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  rw [isFinal_iff_rlp_leftJoinExtensionsProjection]
  constructor
  · intro hq d
    exact (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_vertexFiberMap (q ≫ p) p q rfl (SSet.const d)) hq
  · intro h
    apply rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap (q ≫ p) p q rfl
      (rightFibrations_leftJoinExtensionsProjection _)
    intro v
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    exact h d

private abbrev rightFibrationSliceFiber (p : X ⟶ C) (x : X _⦋0⦌)
    (d : C _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)

private def rightFibrationSliceToKan [X.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨rightFibrationSliceFiber p x d,
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations.comp_mem _ _ (rightFibrations_leftJoinExtensionsProjection _) hp) _⟩

/-- The right mapping space from a base vertex to the image of the chosen
vertex, presented as the original strict fiber of the base overcategory. -/
@[expose] def rightFibrationBaseSliceToKan [C.Quasicategory] (p : X ⟶ C)
    (x : X _⦋0⦌) (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨pullback (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C),
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _⟩

/-- The value at a vertex of the strict Kan-fiber model for a right fibration. -/
@[expose] def rightFibrationFiberToKan (p : X ⟶ C) (hp : rightFibrations p)
    (d : C _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C),
    kanComplex_pullback_of_rightFibrations _ hp _⟩

private theorem isIso_rightFibrationSlicePostcompFiberClass [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    IsIso (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
      (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)) := by
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_rightFibrationSlicePostcompFiberMap p hp x d)

/-- The actual homotopy-class comparison from the vertex overcategory fiber
to the strict fiber, given by inverting the left leg of the slice span. -/
def rightFibrationSliceComparison [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    rightFibrationBaseSliceToKan p x d ⟶ rightFibrationFiberToKan p hp d :=
  letI := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  inv (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (rightFibrationSlicePostcompFiberMap p x d)) ≫
    KanHomotopyCategory.classOf (rightFibrationSliceFiberMap p x d)

private theorem projection_transport_cone {X : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ X}
    (h : a = b) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection b =
      leftJoinExtensionsProjection a := by
  subst b
  simp

private theorem postcompose_transport_cone {X Y : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ X}
    (h : a = b) (p : X ⟶ Y) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsPostcomp b p =
      leftJoinExtensionsPostcomp a p ≫
        eqToHom (congrArg leftJoinExtensions (congrArg (· ≫ p) h)) := by
  subst b
  simp

private theorem postcompose_cone_equal_base {X B : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ X)
    {p q : X ⟶ B} (h : p = q) {b : (Δ[0] : SSet.{u}) ⟶ B} (w : a ≫ p = b) :
    leftJoinExtensionsPostcomp a q ≫
        eqToHom (congrArg leftJoinExtensions ((congrArg (a ≫ ·) h.symm).trans w)) =
      leftJoinExtensionsPostcomp a p ≫ eqToHom (congrArg leftJoinExtensions w) := by
  subst q
  rfl

private theorem vertexFiberMap_congr_cone {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    {f g : X ⟶ Y} (hf : f ≫ q = p) (hg : g ≫ q = p) (h : f = g)
    (probe : (Δ[0] : SSet.{u}) ⟶ B) :
    vertexFiberMap p q f hf probe = vertexFiberMap p q g hg probe := by
  subst g
  rfl

private abbrev basePointFiberToKan {B : SSet.{u}} [B.Quasicategory]
    (d : B _⦋0⦌) (a : (Δ[0] : SSet.{u}) ⟶ B) : KanHomotopyCategory.{u} :=
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  ⟨pullback (leftJoinExtensionsProjection a) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ B),
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _⟩

private theorem classOf_transport_cone_fibre {B : SSet.{u}} [B.Quasicategory]
    {a b : (Δ[0] : SSet.{u}) ⟶ B} (h : a = b) (d : B _⦋0⦌) :
    KanHomotopyCategory.classOf (X := basePointFiberToKan d a) (Y := basePointFiberToKan d b)
      (vertexFiberMap _ _ (eqToHom (congrArg leftJoinExtensions h)) (projection_transport_cone h)
        (SSet.const d)) = eqToHom (congrArg (basePointFiberToKan d) h) := by
  subst b
  simpa only [eqToHom_refl, vertexFiberMap_id] using
    (KanHomotopyCategory.classOf_id (basePointFiberToKan d a))

/-- Compare the strict base mapping spaces when the two chosen vertices
have the same image as point maps. -/
def rightFibrationBaseSliceToKanIsoOfEq {X Y B : SSet.{u}} [B.Quasicategory]
    (p : X ⟶ B) (q : Y ⟶ B) (x : X _⦋0⦌) (y : Y _⦋0⦌) (d : B _⦋0⦌)
    (h : (SSet.const (X := Δ[0]) x) ≫ p = (SSet.const (X := Δ[0]) y) ≫ q) :
    rightFibrationBaseSliceToKan p x d ≅ rightFibrationBaseSliceToKan q y d :=
  eqToIso (congrArg (basePointFiberToKan d) h)

set_option maxHeartbeats 650000 in
/-- The actual Kan comparison from base maps to values commutes with a map
of right fibrations over the same base. Its base isomorphism is induced by
the equality of the image points. -/
theorem rightFibrationSliceComparison_naturality
    {X Y B : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [B.Quasicategory]
    (p : X ⟶ B) (q : Y ⟶ B) (hp : rightFibrations p) (hq : rightFibrations q)
    (f : X ⟶ Y) (hf : f ≫ q = p) (x : X _⦋0⦌) (d : B _⦋0⦌) :
    let y := f.app (op ⦋0⦌) x
    let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
    let b : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    let h : a ≫ p = b ≫ q :=
      (congrArg (a ≫ ·) hf.symm).trans
        ((Category.assoc a f q).symm.trans (congrArg (· ≫ q) (SSet.const_comp x f)))
    rightFibrationSliceComparison p hp x d ≫
        KanHomotopyCategory.classOf (X := rightFibrationFiberToKan p hp d)
          (Y := rightFibrationFiberToKan q hq d) (vertexFiberMap p q f hf (SSet.const d)) =
      (rightFibrationBaseSliceToKanIsoOfEq p q x y d h).hom ≫ rightFibrationSliceComparison q hq y d := by
  intro y a b h
  let hF : a ≫ f = b := SSet.const_comp x f
  let M := leftJoinExtensionsPostcomp a f ≫ eqToHom (congrArg leftJoinExtensions hF)
  let px := leftJoinExtensionsProjection a
  let qy := leftJoinExtensionsProjection b
  have hM : M ≫ qy = px ≫ f := by
    change (leftJoinExtensionsPostcomp a f ≫ eqToHom (congrArg leftJoinExtensions hF)) ≫
      leftJoinExtensionsProjection b = leftJoinExtensionsProjection a ≫ f
    rw [Category.assoc, projection_transport_cone hF]
    exact leftJoinExtensionsPostcomp_projection _ _
  have hMB : M ≫ (qy ≫ q) = px ≫ p := by
    rw [← Category.assoc, hM, Category.assoc, hf]
  let i := eqToHom (congrArg leftJoinExtensions h)
  let probe : (Δ[0] : SSet.{u}) ⟶ B := SSet.const d
  let m := vertexFiberMap (px ≫ p) (qy ≫ q) M hMB probe
  let n := vertexFiberMap p q f hf probe
  let j := vertexFiberMap _ _ i (projection_transport_cone h) probe
  let A := rightFibrationSliceToKan p hp x d
  let D := rightFibrationSliceToKan q hq y d
  let l := rightFibrationSlicePostcompFiberMap p x d
  let r := rightFibrationSliceFiberMap p x d
  let l' := rightFibrationSlicePostcompFiberMap q y d
  let r' := rightFibrationSliceFiberMap q y d
  have hLeft : leftJoinExtensionsPostcomp a p ≫ i = M ≫ leftJoinExtensionsPostcomp b q := by
    dsimp only [M, i]
    rw [Category.assoc, postcompose_transport_cone hF q, ← Category.assoc]
    have he : leftJoinExtensionsPostcomp a f ≫ leftJoinExtensionsPostcomp (a ≫ f) q =
        leftJoinExtensionsPostcomp a (f ≫ q) := rfl
    rw [he]
    exact postcompose_cone_equal_base a hf
      ((Category.assoc a f q).symm.trans (congrArg (· ≫ q) hF))
  have hl : l ≫ j = m ≫ l' := by
    change vertexFiberMap (px ≫ p) _ (leftJoinExtensionsPostcomp a p)
        (leftJoinExtensionsPostcomp_projection _ _) probe ≫
      vertexFiberMap _ _ i (projection_transport_cone h) probe =
      vertexFiberMap (px ≫ p) (qy ≫ q) M hMB probe ≫
        vertexFiberMap (qy ≫ q) _ (leftJoinExtensionsPostcomp b q)
          (leftJoinExtensionsPostcomp_projection _ _) probe
    rw [vertexFiberMap_comp, vertexFiberMap_comp]
    exact vertexFiberMap_congr_cone _ _ hLeft probe
  have hr : r ≫ n = m ≫ r' := by
    change vertexFiberMap (px ≫ p) p px rfl probe ≫ vertexFiberMap p q f hf probe =
      vertexFiberMap (px ≫ p) (qy ≫ q) M hMB probe ≫ vertexFiberMap (qy ≫ q) q qy rfl probe
    rw [vertexFiberMap_comp, vertexFiberMap_comp]
    exact vertexFiberMap_congr_cone _ _ hM.symm probe
  let kl := KanHomotopyCategory.classOf (X := A) (Y := rightFibrationBaseSliceToKan p x d) l
  let kl' := KanHomotopyCategory.classOf (X := D) (Y := rightFibrationBaseSliceToKan q y d) l'
  let kr := KanHomotopyCategory.classOf (X := A) (Y := rightFibrationFiberToKan p hp d) r
  let kr' := KanHomotopyCategory.classOf (X := D) (Y := rightFibrationFiberToKan q hq d) r'
  let km := KanHomotopyCategory.classOf (X := A) (Y := D) m
  let kn := KanHomotopyCategory.classOf (X := rightFibrationFiberToKan p hp d)
    (Y := rightFibrationFiberToKan q hq d) n
  let kj := KanHomotopyCategory.classOf (X := rightFibrationBaseSliceToKan p x d)
    (Y := rightFibrationBaseSliceToKan q y d) j
  have hkl : kl ≫ kj = km ≫ kl' :=
    congrArg (fun z ↦ KanHomotopyCategory.classOf (X := A)
      (Y := rightFibrationBaseSliceToKan q y d) z) hl
  have hkr : kr ≫ kn = km ≫ kr' :=
    congrArg (fun z ↦ KanHomotopyCategory.classOf (X := A)
      (Y := rightFibrationFiberToKan q hq d) z) hr
  let : IsIso kl := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  let : IsIso kl' := isIso_rightFibrationSlicePostcompFiberClass q hq y d
  let E := rightFibrationBaseSliceToKanIsoOfEq p q x y d h
  have hE : E.hom = kj := (classOf_transport_cone_fibre h d).symm
  change (inv kl ≫ kr) ≫ kn = E.hom ≫ inv kl' ≫ kr'
  rw [hE]
  apply (cancel_epi kl).1
  calc
    kl ≫ (inv kl ≫ kr) ≫ kn = kr ≫ kn := by simp
    _ = km ≫ kr' := hkr
    _ = kl ≫ kj ≫ inv kl' ≫ kr' := by rw [← Category.assoc kl, hkl]; simp


/-- The comparison on the actual Kan fibers is invertible everywhere exactly
when the original vertex is final. -/
theorem isFinal_iff_isIso_rightFibrationSliceComparison [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    IsFinal X x ↔ ∀ d, IsIso (rightFibrationSliceComparison p hp x d) := by
  rw [isFinal_iff_rlp_rightFibrationSliceFiberMap]
  apply forall_congr'
  intro d
  let l := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)
  let r := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d)
  let : IsIso l := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  change (monomorphisms SSet.{u}).rlp (rightFibrationSliceFiberMap p x d) ↔ IsIso (inv l ≫ r)
  have h : IsIso (inv l ≫ r) ↔ IsIso r :=
    ⟨fun _ ↦ IsIso.of_isIso_comp_left (inv l) r, fun _ ↦ IsIso.comp_isIso⟩
  rw [h]
  change _ ↔ IsIso (KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d))
  have hc := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := rightFibrationSliceToKan p hp x d) (Y := rightFibrationFiberToKan p hp d)
    (rightFibrationSliceFiberMap p x d)
  constructor
  · intro hr
    exact hc.2 (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hr)
  · intro hs
    have hr := hc.1 hs
    let : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
      (rightFibrationFiberToKan p hp d).isKan
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      (rightFibrations.of_isPullback (isPullback_vertexFiberMap _ _ _ rfl (SSet.const d))
        (rightFibrations_leftJoinExtensionsProjection _)) hr

/-- Use the actual overcategory of the image point, retaining the composite
chosen point map so its two appearances in the slice have the same type. -/
abbrev rightFibrationBaseSlice (p : X ⟶ C) (x : X _⦋0⦌) : Over C :=
  Over.mk (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))

@[expose] def rightFibrationSlicePostcomp (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      rightFibrationBaseSlice p x :=
  Over.homMk (leftJoinExtensionsPostcomp (SSet.const x) p) (leftJoinExtensionsPostcomp_projection _ _)

private def pointSliceProjection (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      Over.mk p :=
  Over.homMk (leftJoinExtensionsProjection (SSet.const x)) rfl

@[expose] def rightFibrationTotalSliceIdentity (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶
      Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) :=
  Over.homMk (SSet.const (pointOvercategoryIdentity x)) (by
    change SSet.const (pointOvercategoryIdentity x) ≫
      (leftJoinExtensionsProjection (SSet.const x) ≫ p) = SSet.const x ≫ p
    rw [← Category.assoc, pointOvercategoryIdentity_comp_projection])

/-- The actual image of the identity in the slice at the chosen vertex. -/
abbrev rightFibrationBaseSliceIdentity (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ⟶ rightFibrationBaseSlice p x :=
  rightFibrationTotalSliceIdentity p x ≫ rightFibrationSlicePostcomp p x

private theorem leftJoinExtensions_transport_right {K : SSet.{u}} {a a' : K ⟶ C}
    (h : a = a') {n : SimplexCategoryᵒᵖ} (t : (leftJoinExtensions a).obj n) :
    ((eqToHom (congrArg leftJoinExtensions h)).app n t).right = t.right := by
  subst a'
  rfl

private theorem rightFibrationBaseSliceIdentity_rightAnodyne [C.Quasicategory]
    (p : X ⟶ C) (x : X _⦋0⦌) :
    rightAnodyneExtensions (rightFibrationBaseSliceIdentity p x).left := by
  let c := p.app (op ⦋0⦌) x
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let h : a ≫ p = SSet.const c := SSet.const_comp x p
  let e := eqToIso (congrArg leftJoinExtensions h)
  have hv : e.hom.app (op ⦋0⦌)
      ((leftJoinExtensionsPostcomp a p).app (op ⦋0⦌) (pointOvercategoryIdentity x)) =
      pointOvercategoryIdentity c := by
    apply Under.UnderMorphism.ext
    change ((eqToHom (congrArg leftJoinExtensions h)).app _ _).right = _
    rw [leftJoinExtensions_transport_right h, pointOvercategoryIdentity_right]
    change (pointOvercategoryIdentity x).right ≫ p = _
    rw [pointOvercategoryIdentity_right]
    exact SSet.const_comp x p
  have he : (rightFibrationBaseSliceIdentity p x).left ≫ e.hom =
      (SSet.const (pointOvercategoryIdentity c) : (Δ[0] : SSet.{u}) ⟶ _) := by
    change (SSet.const (pointOvercategoryIdentity x) ≫ leftJoinExtensionsPostcomp a p) ≫ e.hom = _
    calc
      _ = SSet.const ((leftJoinExtensionsPostcomp a p).app (op ⦋0⦌)
          (pointOvercategoryIdentity x)) ≫ e.hom :=
        congrArg (· ≫ e.hom) (SSet.const_comp _ _)
      _ = _ := (SSet.const_comp _ _).trans (congrArg SSet.const hv)
  let ae : Arrow.mk (rightFibrationBaseSliceIdentity p x).left ≅
      Arrow.mk (SSet.const (pointOvercategoryIdentity c) : (Δ[0] : SSet.{u}) ⟶ _) :=
    Arrow.isoMk (Iso.refl _) e (by
      change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (pointOvercategoryIdentity c) =
        (rightFibrationBaseSliceIdentity p x).left ≫ e.hom
      rw [Category.id_comp, he])
  exact (rightFibrations.llp.arrow_mk_iso_iff ae).2
    (isFinal_pointOvercategoryIdentity c).rightAnodyneExtensions_point

private theorem exists_rightFibrationSlicePostcomp_section (p : X ⟶ C) (hp : rightFibrations p)
    (x : X _⦋0⦌) :
    ∃ s : rightFibrationBaseSlice p x ⟶
      Over.mk (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p),
      s ≫ rightFibrationSlicePostcomp p x = 𝟙 _ ∧
        rightFibrationBaseSliceIdentity p x ≫ s = rightFibrationTotalSliceIdentity p x := by
  let f := rightFibrationSlicePostcomp p x
  let i := rightFibrationTotalSliceIdentity p x
  let j := rightFibrationBaseSliceIdentity p x
  let : Mono j.left := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h : HasLiftingProperty j.left f.left :=
    rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hp
      (SSet.const x) _ inferInstance
  let sq : CommSq i.left j.left f.left (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  let ⟨s, hs₁, hs₂⟩ := (h.sq_hasLift sq).exists_lift.some
  refine ⟨Over.homMk s ?_, Over.OverMorphism.ext hs₂, Over.OverMorphism.ext hs₁⟩
  rw [← f.w, ← Category.assoc, hs₂, Category.id_comp]

/-- A map from the actual vertex overcategory to the original right fibration.
It is obtained by fixing the original identity while lifting along
postcomposition. -/
def rightFibrationSliceRepresentative (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    rightFibrationBaseSlice p x ⟶ Over.mk p :=
  (exists_rightFibrationSlicePostcomp_section p hp x).choose ≫ pointSliceProjection p x

/-- Evaluation at the identity gives the originally chosen point over the
base. Thus the representative preserves the specified class in the fiber. -/
theorem rightFibrationBaseSliceIdentity_comp_representative
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    rightFibrationBaseSliceIdentity p x ≫ rightFibrationSliceRepresentative p hp x =
      rightFibrationPointInclusion p x := by
  rw [rightFibrationSliceRepresentative, ← Category.assoc,
    (exists_rightFibrationSlicePostcomp_section p hp x).choose_spec.2]
  apply Over.OverMorphism.ext
  exact pointOvercategoryIdentity_comp_projection x

set_option backward.isDefEq.respectTransparency false in
/-- The class of the actual slice map gives the comparison of the two strict
Kan fibers. -/
theorem rightFibrationSliceComparison_eq_classOf [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (d : C _⦋0⦌) :
    rightFibrationSliceComparison p hp x d =
      KanHomotopyCategory.classOf (X := rightFibrationBaseSliceToKan p x d)
        (Y := rightFibrationFiberToKan p hp d)
        (vertexFiberMap _ _ (rightFibrationSliceRepresentative p hp x).left
          (Over.w (rightFibrationSliceRepresentative p hp x)) (SSet.const d)) := by
  let s := (exists_rightFibrationSlicePostcomp_section p hp x).choose
  let f := rightFibrationSlicePostcomp p x
  let q := pointSliceProjection p x
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let a := KanHomotopyCategory.classOf (X := rightFibrationBaseSliceToKan p x d)
    (Y := rightFibrationSliceToKan p hp x d) (vertexFiberMap _ _ s.left s.w v)
  let b := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationBaseSliceToKan p x d) (rightFibrationSlicePostcompFiberMap p x d)
  let r := KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (rightFibrationSliceFiberMap p x d)
  let : IsIso b := isIso_rightFibrationSlicePostcompFiberClass p hp x d
  have hf : s.left ≫ f.left = 𝟙 _ := congrArg Over.Hom.left
    (exists_rightFibrationSlicePostcomp_section p hp x).choose_spec.1
  have hab : a ≫ b = 𝟙 _ := by
    change a ≫ KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
      (Y := rightFibrationBaseSliceToKan p x d) (vertexFiberMap _ _ f.left f.w v) = _
    dsimp only [a]
    rw [← KanHomotopyCategory.classOf_comp, vertexFiberMap_comp]
    simp [hf]
    exact KanHomotopyCategory.classOf_id (rightFibrationBaseSliceToKan p x d)
  have ha : a = inv b := by
    rw [← cancel_mono b, hab, IsIso.inv_hom_id]
  change inv b ≫ r = _
  rw [← ha]
  change a ≫ KanHomotopyCategory.classOf (X := rightFibrationSliceToKan p hp x d)
    (Y := rightFibrationFiberToKan p hp d) (vertexFiberMap _ _ q.left q.w v) = _
  dsimp only [a]
  rw [← KanHomotopyCategory.classOf_comp, vertexFiberMap_comp]
  rfl

/-- The slice representative is a pointwise equivalence exactly when the
chosen vertex is final. This uses the strict fibers of its actual source
and target over the original base. -/
theorem isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative
    [X.Quasicategory] [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    IsFinal X x ↔ RightFibrationPointwiseEquivalence (rightFibrationSliceRepresentative p hp x) := by
  rw [isFinal_iff_isIso_rightFibrationSliceComparison p hp x]
  let f := rightFibrationSliceRepresentative p hp x
  have hf (d : C _⦋0⦌) :
      IsIso (rightFibrationSliceComparison p hp x d) ↔
        HasSimplicialHomotopyInverse (vertexFiberMap _ _ f.left f.w (SSet.const d)) := by
    rw [rightFibrationSliceComparison_eq_classOf]
    exact KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := rightFibrationBaseSliceToKan p x d) (Y := rightFibrationFiberToKan p hp d) _
  constructor
  · intro h v
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    exact (hf d).1 (h d)
  · intro h d
    exact (hf d).2 (h (SSet.const d))

/-- A strongly final vertex is contravariantly equivalent to the total space
of the original right fibration over its base. -/
theorem contravariantHEquivalences_rightFibrationPointInclusion_of_isFinal
    (p : X ⟶ C) (x : X _⦋0⦌) (hx : IsFinal X x) :
    contravariantHEquivalences C (rightFibrationPointInclusion p x) :=
  contravariantHEquivalences_of_isRightAnodyne _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hx.rightAnodyneExtensions_point)

section OppositeCone

set_option backward.isDefEq.respectTransparency false

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories.Straightening

private def rightJoinOpIso (A : SSet.{u}) :
    (LeanFormalizations.Quasicategories.simplicialJoin A (Δ[0] : SSet.{u})).op ≅
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) A.op :=
  simplicialJoinOpIso A Δ[0] ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl A.op))

private theorem rightJoinOpIso_inl (A : SSet.{u}) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})) ≫ (rightJoinOpIso A).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) A.op := by
  rw [rightJoinOpIso, Iso.trans_hom, ← Category.assoc, simplicialJoinOpIso_inl]
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem rightJoinOpIso_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (rightJoinOpIso B).hom =
      (rightJoinOpIso A).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map f) := by
  rw [rightJoinOpIso, rightJoinOpIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    simplicialJoinOpIso_naturality, Category.assoc]
  simp only [Category.assoc, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, SSet.opFunctor.map_id,
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private theorem isPushout_rightConeOp (p : X ⟶ C) :
    IsPushout (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) X.op) (SSet.opFunctor.map p)
      ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p))
      (SSet.opFunctor.map (base p)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let h := (IsPushout.of_hasPushout (LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})) p).map SSet.opFunctor
  refine h.of_iso (Iso.refl _) (rightJoinOpIso X) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using rightJoinOpIso_inl X
  · simp
  · simp
  · simp

private def rightConeOpIso (p : X ⟶ C) :
    (relativeRightCone p).op ≅ simplicialRelativeLeftCone (SSet.opFunctor.map p) :=
  (isPushout_rightConeOp p).isoPushout

private theorem rightConeOpIso_cone (p : X ⟶ C) :
    SSet.opFunctor.map (cone p) ≫ (rightConeOpIso p).hom =
      (rightJoinOpIso X).hom ≫ simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) := by
  have h := (isPushout_rightConeOp p).inl_isoPushout_hom
  change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at h
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem rightConeOpIso_naturality {Y : SSet.{u}} {p : X ⟶ C} {q : Y ⟶ C}
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    SSet.opFunctor.map (relativeRightConeMap f hf) ≫ (rightConeOpIso q).hom =
      (rightConeOpIso p).hom ≫ simplicialRelativeLeftConeMap (SSet.opFunctor.map f)
        (by rw [← Functor.map_comp, hf]) := by
  let po := isPushout_rightConeOp p
  refine po.hom_ext ?_ ?_
  · rw [Category.assoc, ← Functor.map_comp_assoc, cone_map, Functor.map_comp, Category.assoc,
      rightConeOpIso_cone, ← Category.assoc (SSet.opFunctor.map _), rightJoinOpIso_naturality,
      Category.assoc (rightJoinOpIso X).hom, Iso.inv_hom_id_assoc]
    have hs := po.inl_isoPushout_hom
    change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at hs
    rw [← Category.assoc, hs, simplicialRelativeLeftConeLeg_map]
    rfl
  · have hs := po.inr_isoPushout_hom
    change SSet.opFunctor.map (base p) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeBase (SSet.opFunctor.map p) at hs
    rw [← Functor.map_comp_assoc, base_map, ← Category.assoc, hs, simplicialRelativeLeftConeBase_map]
    exact (isPushout_rightConeOp q).inr_isoPushout_hom

private theorem rightCone_isCategoricalEquivalence_of_contravariant {P Q : Over C}
    (f : P ⟶ Q) (hf : contravariantHEquivalences C f) :
    SimplicialMap.IsCategoricalEquivalence (relativeRightConeMap f.left f.w) := by
  have h := (covariantHEquivalences_iff ((overOpFunctor C).map f)).1
    ((contravariantHEquivalences_iff f).1 hf)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (SSet.categoricalEquivalences_op_iff _).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso (rightConeOpIso Q.hom).hom).of_postcomp
  rw [rightConeOpIso_naturality]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp h

end OppositeCone

section CoherentClassification

open CategoryTheory.EnrichedCategory
open LeanFormalizations.Quasicategories.Straightening
open LeanFormalizations.Quasicategories.RightMappingComparison
  (enrichedFunctorCategory homMap homMap_comp realizedHomMap vertex vertex_map)
open scoped CategoryTheory.Prod

attribute [local instance] enrichedFunctorCategory
local notation "R" => coherentRealization
local notation "vtx" => coherentRealizationObjectsIso
local notation "I" => 𝟙 (coherentRealization.obj C)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRelativeConeIdentityIso_naturality {P Q : Over C} (f : P ⟶ Q) :
    coherentRelativeConeMap f.left f.w I ≫ (coherentRelativeConeIdentityIso Q.hom).hom =
      (coherentRelativeConeIdentityIso P.hom).hom ≫ coherentRealization.map (relativeRightConeMap f.left f.w) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp, ← Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp]
    exact congrArg coherentRealization.map (cone_map f.left f.w).symm
  · change coherentRelativeConeBase P.hom I ≫ _ = _
    rw [← Category.assoc, coherentRelativeConeMap_base, coherentRelativeConeIdentityIso_base,
      ← Category.assoc, coherentRelativeConeIdentityIso_base, ← coherentRealization.map_comp]
    change coherentRealization.map (base Q.hom) =
      coherentRealization.map (base P.hom ≫ relativeRightConeMap f.left f.w)
    rw [base_map]

private abbrev straighteningComponent {P Q : Over C} (f : P ⟶ Q) (s : C _⦋0⦌) :
    (coherentStraighteningFunctor I |>.obj P).presheaf.value (vertex R vtx s) ⟶
      (coherentStraighteningFunctor I |>.obj Q).presheaf.value (vertex R vtx s) :=
  SimplicialPresheafDiagram.component ((coherentStraighteningFunctor I).map f) (vertex R vtx s)

private abbrev toRealizedConeHom (p : X ⟶ C) (s : C _⦋0⦌) :=
  homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)

private instance (p : X ⟶ C) (s : C _⦋0⦌) : IsIso (toRealizedConeHom p s) :=
  CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso p) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem straighteningComponent_comp_toRealizedConeHom {P Q : Over C}
    (f : P ⟶ Q) (s : C _⦋0⦌) :
    straighteningComponent f s ≫ toRealizedConeHom Q.hom s =
      toRealizedConeHom P.hom s ≫ straighteningValueMap R vtx s f.left f.w := by
  unfold straighteningComponent
  rw [coherentStraighteningFunctor_map_component]
  unfold toRealizedConeHom straighteningValueMap realizedHomMap
  let h := coherentRelativeConeIdentityIso_naturality f
  let hx := (congrArg (fun k : coherentRealization.obj C ⟶ coherentRelativeCone Q.hom I ↦ k.obj (vertex R vtx s))
    (coherentRelativeConeMap_base f.left f.w I))
  let hy := coherentRelativeConeMap_apex I f.left f.w
  let ux := coherentRelativeConeIdentityIso_label P.hom s
  let uy := coherentRelativeConeIdentityIso_apex P.hom
  let vx := coherentRelativeConeIdentityIso_label Q.hom s
  let vy := coherentRelativeConeIdentityIso_apex Q.hom
  let w := relativeRightConeMap f.left f.w
  let wx := (vertex_map R vtx w _).trans (congrArg (vertex R vtx) (map_atBase s f.left f.w))
  let wy := (vertex_map R vtx w _).trans (congrArg (vertex R vtx) (map_apex f.left f.w))
  exact (homMap_comp h hx hy vx vy ((congrArg (coherentRealization.map w).obj ux).trans wx)
    ((congrArg (coherentRealization.map w).obj uy).trans wy)).trans
    (homMap_comp rfl ux uy wx wy _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_straighteningComponent_of_contravariant {P Q : Over C}
    (f : P ⟶ Q) (hf : contravariantHEquivalences C f) (s : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (straighteningComponent f s)) := by
  have hv := (SimplicialMap.isGeometricEquivalence_iff _).1
    (rightCone_isCategoricalEquivalence_of_contravariant f hf)
  have hg : IsIso (toKanHomotopyCategory.map (straighteningValueMap R vtx s f.left f.w)) := by
    have hh := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 hv.1
      (vertex R vtx (atBase P.hom s)) (vertex R vtx (apex P.hom))
    unfold straighteningValueMap realizedHomMap homMap
    rw [Functor.map_comp]
    exact IsIso.comp_isIso
  have hs := congrArg toKanHomotopyCategory.map (straighteningComponent_comp_toRealizedConeHom f s)
  simp only [Functor.map_comp] at hs
  have ht : IsIso (toKanHomotopyCategory.map (straighteningComponent f s) ≫ toKanHomotopyCategory.map (toRealizedConeHom Q.hom s)) :=
    hs.symm ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (toRealizedConeHom Q.hom s))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFirstFiberComparison_toRealized (p : X ⟶ C) (s : C _⦋0⦌) :
    coherentFirstFiberComparison p I s ≫ toRealizedConeHom p s =
      fiberToStraightening R vtx p s := by
  rw [coherentFirstFiberComparison_identity, HigherToposTheory.rightMappingComparison_eq_shared,
    ← Functor.map_comp_assoc]
  unfold fiberToStraightening
  congr 2
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceIso_probe, simplicialRelativeRightConeFiberLift_join]
  exact (fiberLift_join p s).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fiberToStraightening_naturality {P Q : Over C} (f : P ⟶ Q) (s : C _⦋0⦌) :
    (LeanFormalizations.Quasicategories.rightMappingRealization R vtx).map
      (vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s)) ≫ fiberToStraightening R vtx Q.hom s =
      fiberToStraightening R vtx P.hom s ≫ straighteningValueMap R vtx s f.left f.w := by
  have w : f.left ≫ Q.hom = P.hom ≫ 𝟙 C := f.w.trans (Category.comp_id _).symm
  have hmap : relativeFirstFiberBaseChange P.hom Q.hom f.left (𝟙 C) w s =
      vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) := by
    apply pullback.hom_ext
    · simp only [relativeFirstFiberBaseChange, Category.assoc, pullback.congrHom_hom,
        Category.comp_id, simplicialRelativeRightConeFiberMap, vertexFiberMap,
        pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcone : relativeFirstFiberConeMap P.hom Q.hom f.left (𝟙 C) w =
      relativeRightConeMap f.left f.w := by
    rw [relativeFirstFiberConeMap_eq]
    apply pushout.hom_ext
    · change simplicialRelativeJoinLeg P.hom ≫ simplicialRelativeRightConeMap P.hom Q.hom f.left (𝟙 C) w =
        cone P.hom ≫ relativeRightConeMap f.left f.w
      rw [cone_map]
      exact pushout.inl_desc _ _ _
    · change pushout.inr _ P.hom ≫ simplicialRelativeRightConeMap P.hom Q.hom f.left (𝟙 C) w =
        base P.hom ≫ relativeRightConeMap f.left f.w
      rw [base_map, simplicialRelativeRightConeMap_base, Category.id_comp]
      rfl
  have h := coherentRelativeFirstFiber_naturality P.hom Q.hom f.left (𝟙 C) w s
  rw [hmap] at h
  refine h.trans ?_
  apply congrArg (fiberToStraightening R vtx P.hom s ≫ ·)
  let g := relativeRightConeMap f.left f.w
  exact homMap_congr_functor (congrArg coherentRealization.map hcone) _ _
    ((vertex_map R vtx g _).trans (congrArg (vertex R vtx) (map_atBase s f.left f.w)))
    ((vertex_map R vtx g _).trans (congrArg (vertex R vtx) (map_apex f.left f.w)))

private theorem isIso_firstFiber_slice [C.Quasicategory] (p : X ⟶ C) (x : X _⦋0⦌)
    (s : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (fiberToStraightening R vtx (rightFibrationBaseSlice p x).hom s)) := by
  apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
  change simplicialGeometricWeakEquivalences (fiberToStraightening R vtx
    (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)) s)
  rw [SSet.const_comp]
  exact simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection s _

private theorem coherentFirstFiberMap_eq_vertexFiberMap {P Q : Over C} (f : P ⟶ Q)
    (s : C _⦋0⦌) :
    vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) = coherentFirstFiberMap s f := by
  apply pullback.hom_ext
  · rw [vertexFiberMap, pullback.lift_fst, firstFiberMap_fst]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem contravariantHEquivalences_sliceRepresentative_of_pointInclusion
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (h : contravariantHEquivalences C (rightFibrationPointInclusion p x)) :
    contravariantHEquivalences C (rightFibrationSliceRepresentative p hp x) := by
  let f := rightFibrationSliceRepresentative p hp x
  let i := rightFibrationBaseSliceIdentity p x
  have hi : contravariantHEquivalences C i :=
    contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightFibrationBaseSliceIdentity_rightAnodyne p x))
  change contravariantHEquivalences C f
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hi h ⊢
  have hh := rightFibrationBaseSliceIdentity_comp_representative p hp x
  change SimplicialMap.IsCategoricalEquivalence
    ((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map f))
  apply hi.of_precomp
  change SimplicialMap.IsCategoricalEquivalence
    (((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map i)) ≫
      ((simplicialRelativeLeftConeFunctor C.op).map ((overOpFunctor C).map f)))
  rw [← Functor.map_comp, ← Functor.map_comp, hh]
  exact h

private abbrev sliceRepresentativeFiberMap [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) (s : C _⦋0⦌) :=
  let f := rightFibrationSliceRepresentative p hp x
  vertexFiberMap _ _ f.left f.w (SSet.const s)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_sliceRepresentativeFiberMap_comp_firstFiber
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (h : contravariantHEquivalences C (rightFibrationPointInclusion p x)) (s : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
        ((LeanFormalizations.Quasicategories.rightMappingRealization R vtx).map
          (sliceRepresentativeFiberMap p hp x s)) ≫
      toKanHomotopyCategory.map (fiberToStraightening R vtx p s)) := by
  let f := rightFibrationSliceRepresentative p hp x
  have hf := contravariantHEquivalences_sliceRepresentative_of_pointInclusion p hp x h
  let g := vertexFiberMap _ _ f.left f.w (SSet.const s)
  let A := LeanFormalizations.Quasicategories.rightMappingRealization R vtx
  let l := toKanHomotopyCategory.map (fiberToStraightening R vtx (rightFibrationBaseSlice p x).hom s)
  let r := toKanHomotopyCategory.map (fiberToStraightening R vtx p s)
  let t := toKanHomotopyCategory.map (straighteningValueMap R vtx s f.left f.w)
  have ht : IsIso t := by
    have := isIso_straighteningComponent_of_contravariant f hf s
    have he := congrArg toKanHomotopyCategory.map (straighteningComponent_comp_toRealizedConeHom f s)
    simp only [Functor.map_comp] at he
    have hc : IsIso (toKanHomotopyCategory.map (toRealizedConeHom (rightFibrationBaseSlice p x).hom s) ≫ t) :=
      he ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (toRealizedConeHom (rightFibrationBaseSlice p x).hom s)) t
  have hl : IsIso l := isIso_firstFiber_slice p x s
  have hn : toKanHomotopyCategory.map (A.map g) ≫ r = l ≫ t := by
    dsimp only [r, l, t]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (fiberToStraightening_naturality f s)
  exact hn.symm ▸ IsIso.comp_isIso

set_option backward.isDefEq.respectTransparency false in
/-- For a contravariantly equivalent point inclusion, the map from the strict fiber
of the original base slice to the strict fiber of the original right fibration has
a retraction in the Kan homotopy category. -/
theorem isSplitMono_sliceRepresentativeFiberMap_of_contravariantHEquivalences
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (h : contravariantHEquivalences C (rightFibrationPointInclusion p x)) (s : C _⦋0⦌) :
    IsSplitMono (toKanHomotopyCategory.map
      (vertexFiberMap _ _ (rightFibrationSliceRepresentative p hp x).left
        (rightFibrationSliceRepresentative p hp x).w (SSet.const s))) := by
  let g := sliceRepresentativeFiberMap p hp x s
  let A := LeanFormalizations.Quasicategories.rightMappingRealization R vtx
  let r := toKanHomotopyCategory.map (fiberToStraightening R vtx p s)
  let hP := toKanHomotopyCategory.map (coherentRightMappingProjection.app
    (pullback (rightFibrationBaseSlice p x).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)))
  let hQ := toKanHomotopyCategory.map (coherentRightMappingProjection.app
    (pullback (Over.mk p).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)))
  have hNat : toKanHomotopyCategory.map (A.map g) ≫ hQ = hP ≫ toKanHomotopyCategory.map g := by
    simpa only [Functor.map_comp, Functor.id_map, A, hP, hQ] using
      congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality g)
  have hQIso : IsIso hQ := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  have hComp : IsIso (toKanHomotopyCategory.map (A.map g) ≫ r) :=
    isIso_sliceRepresentativeFiberMap_comp_firstFiber p hp x h s
  let s := inv hQ ≫ r ≫ inv (toKanHomotopyCategory.map (A.map g) ≫ r) ≫ hP
  refine ⟨⟨s, ?_⟩⟩
  have hPIso : IsIso hP := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  apply (cancel_epi hP).1
  change hP ≫ toKanHomotopyCategory.map g ≫ s = hP ≫ 𝟙 _
  rw [← Category.assoc hP, ← hNat, Category.assoc, Category.comp_id]
  simp [s, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A contravariantly equivalent point inclusion exhibits the chosen vertex
as final in the original total quasicategory. -/
theorem isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (h : contravariantHEquivalences C (rightFibrationPointInclusion p x)) :
    IsFinal X x := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let f := rightFibrationSliceRepresentative p hp x
  apply (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p hp x).2
  intro v
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  rw [SSet.yonedaEquiv_symm_zero]
  let g := vertexFiberMap _ _ f.left f.w (SSet.const s)
  let A := LeanFormalizations.Quasicategories.rightMappingRealization R vtx
  let r := toKanHomotopyCategory.map (fiberToStraightening R vtx p s)
  have hc : IsIso (toKanHomotopyCategory.map (A.map g) ≫ r) :=
    isIso_sliceRepresentativeFiberMap_comp_firstFiber p hp x h s
  have hr : Mono r := by
    have := mono_coherentFirstFiberComparison_of_rightFibrations p hp s
    dsimp only [r]
    rw [← coherentFirstFiberComparison_toRealized, Functor.map_comp]
    infer_instance
  have hr' : IsSplitEpi r :=
    ⟨⟨inv (toKanHomotopyCategory.map (A.map g) ≫ r) ≫ toKanHomotopyCategory.map (A.map g),
      by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have hrIso := isIso_of_mono_of_isSplitEpi r
  have hg : IsIso (toKanHomotopyCategory.map (A.map g)) :=
    IsIso.of_isIso_comp_right _ r
  have hProj := fun K ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence K)
  have hNat := congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality g)
  simp only [Functor.map_comp] at hNat
  have hl' := hProj ((rightFibrationBaseSliceToKan p x s).obj)
  have hr'' := hProj ((rightFibrationFiberToKan p hp s).obj)
  have hg' : IsIso (toKanHomotopyCategory.map g) := by
    have hComp : IsIso (toKanHomotopyCategory.map
        (coherentRightMappingProjection.app ((rightFibrationBaseSliceToKan p x s).obj)) ≫
      toKanHomotopyCategory.map g) := hNat ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map
      (coherentRightMappingProjection.app ((rightFibrationBaseSliceToKan p x s).obj))) _
  let : (pullback (rightFibrationBaseSlice p x).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    (rightFibrationBaseSliceToKan p x s).isKan
  let : (pullback (Over.mk p).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    (rightFibrationFiberToKan p hp s).isKan
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1 hg'

/-- The final-object and contravariant-equivalence conditions of HTT
Proposition 4.4.4.5 for the original right fibration and the original point. -/
theorem isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌) :
    SimplicialMap.IsHFinal x ↔ contravariantHEquivalences C (rightFibrationPointInclusion p x) := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  exact (SimplicialMap.isHFinal_iff_isFinal x).trans
    ⟨contravariantHEquivalences_rightFibrationPointInclusion_of_isFinal p x,
      isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion p hp x⟩

/-- The adjoint transformation associated to the chosen point of a classified
right fibration. Its domain is the straightening of the actual point map. -/
abbrev rightFibrationPointAdjoint (p : X ⟶ C) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) :=
  ((coherentStraighteningAdjunction I).homEquiv _ F).symm
    (rightFibrationPointInclusion p x ≫ m)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_component_iff_fiber_of_isIso_firstFiber
    (p : X ⟶ C) (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) (s : C _⦋0⦌)
    (h : IsIso (toKanHomotopyCategory.map (fiberToStraightening R vtx p s))) :
    IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction I).homEquiv (Over.mk p) F).symm m) (vertex R vtx s))) ↔
      IsIso (toKanHomotopyCategory.map (coherentFirstFiberMap s m)) := by
  have hs := congrArg toKanHomotopyCategory.map (coherentFirstFiberComparison_toRealized p s)
  rw [Functor.map_comp] at hs
  have ht : IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s) ≫
    toKanHomotopyCategory.map (toRealizedConeHom p s)) := hs.symm ▸ h
  have : IsIso (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s)) :=
    IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (toRealizedConeHom p s))
  let c := SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction I).homEquiv (Over.mk p) F).symm m) (coherentUnstraighteningLabel I s)
  change IsIso (toKanHomotopyCategory.map c) ↔ _
  have hMate := coherentFirstFiberComparison_mate (p := p) (φ := I) (s := s) F m
  change _ = coherentFirstFiberComparison p I s ≫ c at hMate
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (coherentFirstFiberComparison p I s)),
    ← Functor.map_comp, ← hMate, coherentRightMappingAdjunction_isIso_kanClass_iff,
    Functor.map_comp, isIso_comp_right_iff]

/-- The point transformation becomes an equivalence objectwise in the Kan
homotopy category exactly when the chosen vertex is final. -/
theorem isFinal_iff_isIso_rightFibrationPointAdjoint [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m) :
    IsFinal X x ↔ ∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (SimplicialPresheafDiagram.component (rightFibrationPointAdjoint p x F m) (vertex R vtx s))) := by
  let i := rightFibrationBaseSliceIdentity p x
  let e := rightFibrationSliceRepresentative p hp x
  have hi : contravariantHEquivalences C i := contravariantHEquivalences_of_isRightAnodyne _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightFibrationBaseSliceIdentity_rightAnodyne p x))
  rw [isFinal_iff_isIso_rightFibrationSliceComparison p hp x]
  refine forall_congr' fun s ↦ ?_
  have he : rightFibrationPointInclusion p x ≫ m = i ≫ e ≫ m := by
    rw [← Category.assoc, rightFibrationBaseSliceIdentity_comp_representative]
  have hi' := isIso_straighteningComponent_of_contravariant i hi s
  change IsIso (rightFibrationSliceComparison p hp x s) ↔
    IsIso (toKanHomotopyCategory.map (SimplicialPresheafDiagram.component
      (((coherentStraighteningAdjunction I).homEquiv _ F).symm (rightFibrationPointInclusion p x ≫ m))
      (vertex R vtx s)))
  rw [he, Adjunction.homEquiv_naturality_left_symm, SimplicialPresheafDiagram.component_comp,
    Functor.map_comp, isIso_comp_left_iff]
  have hComp := isIso_component_iff_fiber_of_isIso_firstFiber
    (rightFibrationBaseSlice p x).hom F (e ≫ m) s (isIso_firstFiber_slice p x s)
  refine Iff.trans ?_ hComp.symm
  rw [← coherentFirstFiberMap_eq_vertexFiberMap]
  have hw : vertexFiberMap _ _ (e ≫ m).left (e ≫ m).w (SSet.const s) =
      vertexFiberMap _ _ e.left e.w (SSet.const s) ≫ vertexFiberMap _ _ m.left m.w (SSet.const s) :=
    (vertexFiberMap_comp _ _ _ _ _ e.w m.w _).symm
  change IsIso (rightFibrationSliceComparison p hp x s) ↔
    IsIso (toKanHomotopyCategory.map (vertexFiberMap _ _ (e ≫ m).left (e ≫ m).w (SSet.const s)))
  rw [hw, Functor.map_comp]
  have : IsIso (toKanHomotopyCategory.map (vertexFiberMap _ _ m.left m.w (SSet.const s))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hm (SSet.const s)))
  rw [isIso_comp_right_iff, rightFibrationSliceComparison_eq_classOf]
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := rightFibrationBaseSliceToKan p x s) (Y := rightFibrationFiberToKan p hp s) _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

section EnrichedAction

open MonoidalCategory
open scoped MonoidalCategory

private abbrev representedPointDiagram (c : C _⦋0⦌) :
    SimplicialPresheafDiagram (coherentRealization.obj C) :=
  ⟨enrichedHomPresheaf I (vertex R vtx c)⟩

private def coherentPointCollapse (c : C _⦋0⦌) :
    coherentRelativeCone (pointMap c) I ⟶ coherentRealization.obj C :=
  (coherentRelativeConeIdentityIso (pointMap c)).hom ≫ coherentRealization.map (pointConeCollapse c)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentPointCollapse_base (c : C _⦋0⦌) :
    coherentRelativeConeBase (pointMap c) I ≫ coherentPointCollapse c = I := by
  rw [coherentPointCollapse, ← Category.assoc, coherentRelativeConeIdentityIso_base,
    ← coherentRealization.map_comp]
  change coherentRealization.map (base (pointMap c) ≫ pointConeCollapse c) = _
  rw [base_pointConeCollapse, coherentRealization.map_id]

private theorem coherentPointCollapse_apex (c : C _⦋0⦌) :
    (coherentPointCollapse c).obj (coherentRelativeConeApex (pointMap c) I) = vertex R vtx c := by
  change (coherentRealization.map (pointConeCollapse c)).obj
    ((coherentRelativeConeIdentityIso (pointMap c)).hom.obj (coherentRelativeConeApex (pointMap c) I)) = _
  rw [coherentRelativeConeIdentityIso_apex]
  exact (vertex_map R vtx (pointConeCollapse c) (apex (pointMap c))).trans
    (congrArg (vertex R vtx) (pointConeCollapse_apex c))

private def pointStraighteningComparison (c : C _⦋0⦌) :
    (coherentStraighteningFunctor I).obj (Over.mk (pointMap c)) ⟶ representedPointDiagram c :=
  SimplicialPresheaf.Transformation.ofAction
    (fun b ↦ homMap (coherentPointCollapse c)
      (congrArg (fun g : coherentRealization.obj C ⟶ coherentRealization.obj C ↦ g.obj b)
        (coherentPointCollapse_base c)) (coherentPointCollapse_apex c))
    (fun x y ↦ by
      have h := homPresheafComparison_action I (coherentRelativeConeBase (pointMap c) I) I
        (coherentPointCollapse c) (by rw [coherentPointCollapse_base, Category.id_comp])
        (coherentRelativeConeApex (pointMap c) I) (vertex R vtx c) (coherentPointCollapse_apex c) x y
      exact h)

set_option backward.isDefEq.respectTransparency false in
private theorem pointStraighteningComparison_factor (s c : C _⦋0⦌) :
    SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s) =
      toRealizedConeHom (pointMap c) s ≫ pointToRealizedHom R vtx s c := by
  unfold pointStraighteningComparison SimplicialPresheafDiagram.component
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact (homMap_comp rfl
    (coherentRelativeConeIdentityIso_label (pointMap c) s)
    (coherentRelativeConeIdentityIso_apex (pointMap c))
    ((vertex_map R vtx (pointConeCollapse c) _).trans (congrArg (vertex R vtx) (pointConeCollapse_atBase s c)))
    ((vertex_map R vtx (pointConeCollapse c) _).trans (congrArg (vertex R vtx) (pointConeCollapse_apex c)))
    _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pointStraighteningComparison (s c : C _⦋0⦌) :
    IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s)) := by
  rw [pointStraighteningComparison_factor]
  have hp (d : ℕ) : PreservesColimit
      (span (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) (pointMap c))
        (R ⋙ CoherentWeight.degree d) := by
    have hDegree : CoherentWeight.degree.{u} d =
        degreewiseCategories.{u} ⋙ (evaluation SimplexCategoryᵒᵖ Cat.{u,u}).obj (op ⦋d⦌) := rfl
    rw [hDegree]
    infer_instance
  have := isIso_pointToRealizedHom R coherentRealizationStdSimplexIso vtx s c hp
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def pointStraighteningUnit (c : C _⦋0⦌) :
    (𝟙_ SSet.{u}) ⟶ ((coherentStraighteningFunctor I).obj (Over.mk (pointMap c))).presheaf.value
      (vertex R vtx c) :=
  letI : IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c)) :=
    isIso_pointStraighteningComparison c c
  eId SSet.{u} (vertex R vtx c) ≫
    inv (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c))

set_option backward.isDefEq.respectTransparency false in
private theorem pointStraighteningUnit_comp (c : C _⦋0⦌) :
    pointStraighteningUnit c ≫
      SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c) =
    eId SSet.{u} (vertex R vtx c) := by
  let : IsIso (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx c)) :=
    isIso_pointStraighteningComparison c c
  rw [pointStraighteningUnit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The simplicial map inducing the H-enriched comparison associated to a
point of the value at the candidate representing object. -/
def rightFibrationEnrichedRepresentingMap (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    (s c : C _⦋0⦌) (η : 𝟙_ SSet.{u} ⟶ F.presheaf.value (vertex R vtx c)) :
    (vertex R vtx s ⟶[SSet.{u}] vertex R vtx c) ⟶ F.presheaf.value (vertex R vtx s) :=
  (ρ_ _).inv ≫ (vertex R vtx s ⟶[SSet.{u}] vertex R vtx c) ◁ η ≫
    F.presheaf.action (vertex R vtx s) (vertex R vtx c)

set_option backward.isDefEq.respectTransparency false in
private theorem pointAdjoint_component_eq_action
    (F : SimplicialPresheafDiagram (coherentRealization.obj C)) (c s : C _⦋0⦌)
    (α : (coherentStraighteningFunctor I).obj (Over.mk (pointMap c)) ⟶ F) :
    SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s) ≫
        rightFibrationEnrichedRepresentingMap F s c (pointStraighteningUnit c ≫
          SimplicialPresheafDiagram.component α (vertex R vtx c)) =
      SimplicialPresheafDiagram.component α (vertex R vtx s) := by
  let S := ((coherentStraighteningFunctor I).obj (Over.mk (pointMap c))).presheaf
  let b := vertex R vtx s
  let a := vertex R vtx c
  let δ := pointStraighteningUnit c
  let β := pointStraighteningComparison c
  let ψ := (ρ_ (b ⟶[SSet.{u}] a)).inv ≫ (b ⟶[SSet.{u}] a) ◁ δ ≫ S.action b a
  have hα : ψ ≫ SimplicialPresheafDiagram.component α b =
      rightFibrationEnrichedRepresentingMap F s c (δ ≫ SimplicialPresheafDiagram.component α a) := by
    unfold rightFibrationEnrichedRepresentingMap ψ
    rw [Category.assoc, Category.assoc, SimplicialPresheaf.Transformation.action_naturality α,
      ← whiskerLeft_comp_assoc]
  have hβ : ψ ≫ SimplicialPresheafDiagram.component β b = 𝟙 _ := by
    unfold ψ
    rw [Category.assoc, Category.assoc, SimplicialPresheaf.Transformation.action_naturality β,
      ← whiskerLeft_comp_assoc, pointStraighteningUnit_comp]
    change (ρ_ _).inv ≫ (b ⟶[SSet.{u}] a) ◁ eId SSet.{u} a ≫
        (enrichedHomPresheaf I a).action b a = _
    rw [enrichedHomPresheaf_action]
    change (ρ_ _).inv ≫ (b ⟶[SSet.{u}] a) ◁ eId SSet.{u} a ≫
        (𝟙 _) ▷ (a ⟶[SSet.{u}] a) ≫ eComp SSet.{u} b a a = _
    rw [id_whiskerRight, Category.id_comp, e_comp_id]
  let := isIso_pointStraighteningComparison s c
  have hψ : ψ = inv (SimplicialPresheafDiagram.component β b) := by
    rw [← cancel_mono (SimplicialPresheafDiagram.component β b), IsIso.inv_hom_id]
    exact hβ
  rw [← hα, hψ, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

section ClassifiedPoint

private abbrev QReal := LeanFormalizations.Quasicategories.rightMappingRealization R vtx

private abbrev strictPointOfPointMap (c : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ pullback (pointMap c) (pointMap c) :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

private theorem homMap_eId {A D : SmallSimplicialCategory.{u}} (f : A ⟶ D)
    {b : A} {c : D} (h : f.obj b = c) :
    eId SSet.{u} b ≫ homMap f h h = eId SSet.{u} c := by
  subst c
  unfold homMap
  rw [← Category.assoc, ← f.map_id b]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem pointStraighteningUnit_eq_firstFiber (c : C _⦋0⦌)
    (u : 𝟙_ SSet.{u} ⟶ QReal.obj (Δ[0] : SSet.{u})) :
    u ≫ QReal.map (strictPointOfPointMap c) ≫ coherentFirstFiberComparison (pointMap c) I c =
      pointStraighteningUnit c := by
  let q := pointMap c
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let T := pullback q q
  let h := SSet.stdSimplex.isTerminalObj₀
  let f := pointConeCollapse c
  let g := LeanFormalizations.Quasicategories.rightMappingSpaceMapTo f (atBase q c) (apex q)
    (pointConeCollapse_atBase c c) (pointConeCollapse_apex c)
  have hq : q.app (op ⦋0⦌) z = c := by
    change SSet.yonedaEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) = c
    exact SSet.yonedaEquiv_const _
  let v : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace z z :=
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ z z).symm
      ⟨(h.from _), h.hom_ext _ _, h.hom_ext _ _⟩
  let j := LeanFormalizations.Quasicategories.rightMappingSpaceMapTo q z z hq hq
  have hgj : fiberLift q c ≫ g = v ≫ j := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ c c).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv,
        LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv, fiberLift_join,
        Category.assoc, cone_pointConeCollapse c]
    change _ = ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ z z)
      ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ z z).symm _)).val ≫ q
    rw [Equiv.apply_symm_apply, SSet.comp_const]
    exact (SSet.comp_const _ _).symm
  let L {D : SSet.{u}} := LeanFormalizations.Quasicategories.rightMappingComparison R vtx (X := D)
  have hg : QReal.map g ≫ L c c = L (atBase q c) (apex q) ≫ pointToRealizedHom R vtx c c :=
    rightMappingComparison_naturality_to R vtx f _ _ _ _
  have hj : QReal.map j ≫ L c c =
      L z z ≫ homMap (coherentRealization.map q)
        ((vertex_map R vtx q z).trans (congrArg (vertex R vtx) hq))
        ((vertex_map R vtx q z).trans (congrArg (vertex R vtx) hq)) :=
    rightMappingComparison_naturality_to R vtx q z z hq hq
  let b := vertex R vtx z
  let μ := homMap (coherentRealization.map q)
    ((vertex_map R vtx q z).trans (congrArg (vertex R vtx) hq))
    ((vertex_map R vtx q z).trans (congrArg (vertex R vtx) hq))
  have hunit : eId SSet.{u} b ≫ μ = eId SSet.{u} (vertex R vtx c) :=
    homMap_eId _ _
  let := isIso_pointStraighteningComparison c c
  apply (cancel_mono (SimplicialPresheafDiagram.component (pointStraighteningComparison c)
    (vertex R vtx c))).1
  rw [pointStraighteningUnit_comp]
  rw [pointStraighteningComparison_factor, Category.assoc, Category.assoc,
    ← Category.assoc (coherentFirstFiberComparison _ _ _),
    coherentFirstFiberComparison_toRealized, fiberToStraightening, Category.assoc, ← hg]
  change u ≫ QReal.map (strictPointOfPointMap c) ≫ QReal.map (fiberLift q c) ≫ QReal.map g ≫ L c c = _
  have hQ : QReal.map (fiberLift q c) ≫ QReal.map g = QReal.map v ≫ QReal.map j :=
    (QReal.map_comp _ _).symm.trans ((congrArg QReal.map hgj).trans (QReal.map_comp _ _))
  rw [← Category.assoc (QReal.map (fiberLift q c)), hQ, Category.assoc, hj,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  change _ ≫ μ = _
  exact (congrArg (· ≫ μ) (homsSubterminal_point b b _ (eId SSet.{u} b))).trans hunit

private theorem exists_QRealPoint : Nonempty (𝟙_ SSet.{u} ⟶ QReal.obj (Δ[0] : SSet.{u})) := by
  let π := coherentRightMappingProjection.app (Δ[0] : SSet.{u})
  have hπ := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences π
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  have hs := (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory π hπ).2
  obtain ⟨v, -⟩ := hs (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  exact ⟨SSet.const v⟩

set_option backward.isDefEq.respectTransparency false in
private theorem map_QAdj_symm_injective {A K : SSet.{u}} [K.KanComplex]
    {f g : A ⟶ (LeanFormalizations.Quasicategories.rightMappingSingular vtx).obj K}
    (h : toKanHomotopyCategory.map ((coherentRightMappingAdjunction.homEquiv A K).symm f) =
      toKanHomotopyCategory.map ((coherentRightMappingAdjunction.homEquiv A K).symm g)) : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  have hi := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingCounit_geometricWeakEquivalence K)
  simp only [Adjunction.homEquiv_counit, Functor.map_comp] at h
  have hQ := (cancel_mono (toKanHomotopyCategory.map (coherentRightMappingAdjunction.counit.app K))).1 h
  have hf := congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality f)
  have hg := congrArg toKanHomotopyCategory.map (coherentRightMappingProjection.naturality g)
  simp only [Functor.map_comp, Functor.id_map] at hf hg
  have hπ := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    (coherentRightMappingProjection.app A) (coherentRightMappingProjection_geometricWeakEquivalence A)
  apply (cancel_epi (toKanHomotopyCategory.map (coherentRightMappingProjection.app A))).1
  rw [← hf, ← hg, hQ]

/-- Evaluate the adjoint of a map from an actual point into an unstraightening
at the enriched identity of the base point. -/
def coherentUnstraighteningPointValue
    (F : SimplicialPresheafDiagram (coherentRealization.obj C)) (c : C _⦋0⦌)
    (t : Over.mk (pointMap c) ⟶ (coherentUnstraighteningFunctor I).obj F) :
    𝟙_ SSet.{u} ⟶ F.presheaf.value (vertex R vtx c) :=
  pointStraighteningUnit c ≫ SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction I).homEquiv _ F).symm t) (vertex R vtx c)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen value is the class of the original point of unstraightening
under the canonical comparison between the diagram value and its strict
fiber. The equation holds in the geometric localization. -/
theorem coherentUnstraighteningPointValue_comp_fiberComparison
    (F : SimplicialPresheafDiagram (coherentRealization.obj C)) [∀ b, (F.presheaf.value b).KanComplex]
    (c : C _⦋0⦌) (t : Over.mk (pointMap c) ⟶ (coherentUnstraighteningFunctor I).obj F) :
    toKanHomotopyCategory.map (coherentUnstraighteningPointValue F c t ≫ coherentUnstraighteningFunctorFiberComparison I F c) =
      toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        pullback.lift t.left (𝟙 _) (t.w.trans (Category.id_comp _).symm)) := by
  let K := F.presheaf.value (coherentUnstraighteningLabel I c)
  let i := (coherentUnstraighteningFunctorFiberIso I F c).hom
  let j := coherentUnstraighteningFunctorFiberComparison I F c
  let k : (Δ[0] : SSet.{u}) ⟶ coherentUnstraighteningFunctorFiber I F c :=
    pullback.lift t.left (𝟙 _) (t.w.trans (Category.id_comp _).symm)
  let b := SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})
  let z : (𝟙_ SSet.{u}) ⟶ K := coherentUnstraighteningPointValue F c t
  let u := Classical.choice exists_QRealPoint.{u}
  let π := coherentRightMappingProjection
  let adj := coherentRightMappingAdjunction
  have hπe : u ≫ π.app (Δ[0] : SSet.{u}) = b := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hk : strictPointOfPointMap c ≫ coherentFirstFiberMap c t = k := by
    apply pullback.hom_ext
    · rw [Category.assoc, firstFiberMap_fst, ← Category.assoc]
      change (pullback.lift (𝟙 _) (𝟙 _) _ ≫ pullback.fst _ _) ≫ t.left =
        pullback.lift t.left (𝟙 _) _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hu : z = u ≫ (adj.homEquiv _ _).symm (k ≫ i) := by
    unfold z coherentUnstraighteningPointValue
    change pointStraighteningUnit c ≫ SimplicialPresheafDiagram.component
      (((coherentStraighteningAdjunction I).homEquiv (Over.mk (pointMap c)) F).symm t)
      (coherentUnstraighteningLabel I c) = _
    rw [← pointStraighteningUnit_eq_firstFiber c u, Category.assoc, Category.assoc,
      ← coherentFirstFiberComparison_mate (p := pointMap c) (φ := I) (s := c) F t]
    have h := adj.homEquiv_naturality_left_symm (strictPointOfPointMap c)
      (coherentFirstFiberMap c t ≫ i)
    have hk' : strictPointOfPointMap c ≫ (coherentFirstFiberMap c t ≫ i) = k ≫ i := by
      rw [← Category.assoc, hk]
    exact congrArg (u ≫ ·) (h.symm.trans (congrArg (adj.homEquiv _ K).symm hk'))
  change toKanHomotopyCategory.map (z ≫ j) = toKanHomotopyCategory.map (b ≫ k)
  apply (cancel_mono (toKanHomotopyCategory.map i)).1
  simp only [← Functor.map_comp, Category.assoc]
  apply map_QAdj_symm_injective (K := K)
  have hj : j ≫ i = (adj.homEquiv K K) (π.app K) :=
    coherentUnstraighteningFunctorFiberComparison_comp_iso I F c
  have hz : (adj.homEquiv _ K).symm (z ≫ (adj.homEquiv K K) (π.app K)) = π.app _ ≫ z := by
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact π.naturality z
  change toKanHomotopyCategory.map ((adj.homEquiv _ K).symm (z ≫ j ≫ i)) =
    toKanHomotopyCategory.map ((adj.homEquiv _ K).symm (b ≫ k ≫ i))
  rw [hj, hz, hu]
  let a := (adj.homEquiv (Δ[0] : SSet.{u}) K).symm (k ≫ i)
  change toKanHomotopyCategory.map (π.app (𝟙_ SSet.{u}) ≫ u ≫ a) =
    toKanHomotopyCategory.map ((adj.homEquiv _ K).symm (b ≫ k ≫ i))
  have hπIso := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence (Δ[0] : SSet.{u}))
  have hQb : toKanHomotopyCategory.map (π.app (𝟙_ SSet.{u}) ≫ u) = toKanHomotopyCategory.map (QReal.map b) := by
    apply (cancel_mono (toKanHomotopyCategory.map (π.app (Δ[0] : SSet.{u})))).1
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hπe, π.naturality b, Functor.id_map]
  rw [← Category.assoc, Functor.map_comp, hQb, ← Functor.map_comp]
  exact congrArg toKanHomotopyCategory.map (adj.homEquiv_naturality_left_symm b (k ≫ i)).symm

/-- Regard the original chosen vertex as a point of the total space over its
image vertex in the base. -/
def rightFibrationPointAtImage (p : X ⟶ C) (x : X _⦋0⦌) :
    Over.mk (pointMap (p.app (op ⦋0⦌) x)) ⟶ Over.mk p :=
  Over.homMk (SSet.const x) (SSet.const_comp x p)

private theorem overMk_eqToHom_left {A : SSet.{u}} {a a' : A ⟶ C} (h : a = a') :
    (eqToHom (congrArg Over.mk h)).left = 𝟙 A := by
  subst a'
  rfl

private theorem rightFibrationPointAtImage_transport (p : X ⟶ C) (x : X _⦋0⦌) :
    eqToHom (congrArg Over.mk (SSet.const_comp x p).symm) ≫ rightFibrationPointInclusion p x =
      rightFibrationPointAtImage p x := by
  apply Over.OverMorphism.ext
  change (eqToHom (congrArg Over.mk (SSet.const_comp x p).symm)).left ≫ SSet.const x = SSet.const x
  have h := overMk_eqToHom_left (A := (Δ[0] : SSet.{u})) (SSet.const_comp x p).symm
  exact (congrArg (· ≫ SSet.const x) h).trans (Category.id_comp _)

/-- The point of the diagram value determined by the chosen original object
and the map into coherent unstraightening. -/
abbrev rightFibrationClassifiedPoint (p : X ⟶ C) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) :
    𝟙_ SSet.{u} ⟶ F.presheaf.value (vertex R vtx (p.app (op ⦋0⦌) x)) :=
  coherentUnstraighteningPointValue F _ (rightFibrationPointAtImage p x ≫ m)

/-- After comparison with the strict fiber, the class of the representing
point is the image of the original chosen vertex under the given
classification map. -/
theorem rightFibrationClassifiedPoint_comp_fiberComparison (p : X ⟶ C) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C)) [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F) :
    toKanHomotopyCategory.map (rightFibrationClassifiedPoint p x F m ≫
      coherentUnstraighteningFunctorFiberComparison I F (p.app (op ⦋0⦌) x)) =
    toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
      pullback.lift (SSet.const x ≫ m.left) (𝟙 _) (by
        rw [Category.assoc, m.w, SSet.const_comp, Category.id_comp]
        rfl)) :=
  coherentUnstraighteningPointValue_comp_fiberComparison F _ (rightFibrationPointAtImage p x ≫ m)

set_option backward.isDefEq.respectTransparency false in
/-- The actual H-enriched Yoneda comparisons at the point of the classifying
presheaf are isomorphisms exactly when the chosen object is final. -/
theorem isFinal_iff_isIso_rightFibrationEnrichedRepresentingMap [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m) :
    IsFinal X x ↔ ∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (rightFibrationEnrichedRepresentingMap F s (p.app (op ⦋0⦌) x) (rightFibrationClassifiedPoint p x F m))) := by
  rw [isFinal_iff_isIso_rightFibrationPointAdjoint p hp x F m hm]
  refine forall_congr' fun s ↦ ?_
  let c := p.app (op ⦋0⦌) x
  let P := Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)
  let P' := Over.mk (pointMap c)
  let α := ((coherentStraighteningAdjunction I).homEquiv P' F).symm
    (rightFibrationPointAtImage p x ≫ m)
  let e : P' ≅ P := eqToIso (congrArg Over.mk (SSet.const_comp x p).symm)
  have hα : α = (coherentStraighteningFunctor I).map e.hom ≫ rightFibrationPointAdjoint p x F m := by
    dsimp only [α, e, eqToIso.hom]
    rw [← rightFibrationPointAtImage_transport, Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  have hcomp := pointAdjoint_component_eq_action F c s α
  change _ ≫ rightFibrationEnrichedRepresentingMap F s c (rightFibrationClassifiedPoint p x F m) =
    _ at hcomp
  have hβ := isIso_pointStraighteningComparison s c
  have h := congrArg toKanHomotopyCategory.map hcomp
  rw [Functor.map_comp] at h
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map
    (SimplicialPresheafDiagram.component (pointStraighteningComparison c) (vertex R vtx s))), h,
    hα, SimplicialPresheafDiagram.component_comp, Functor.map_comp]
  have hi : IsIso (toKanHomotopyCategory.map (straighteningComponent e.hom s)) :=
    Functor.map_isIso ((coherentStraighteningFunctor I) ⋙ {
      obj G := G.presheaf.value (vertex R vtx s)
      map f := SimplicialPresheafDiagram.component f _
      map_id _ := SimplicialPresheafDiagram.component_id _ _
      map_comp f g := SimplicialPresheafDiagram.component_comp f g _
    } ⋙ toKanHomotopyCategory) e.hom
  exact (isIso_comp_left_iff (toKanHomotopyCategory.map (straighteningComponent e.hom s)) _).symm

/-- HTT Proposition 4.4.4.5 for a pointwise Kan classifying diagram and its
coherent unstraightening over the original base. The comparison is the
enriched action at the class of the given original object. -/
theorem representableRightFibration_coherent_tfae [X.Quasicategory] [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (x : X _⦋0⦌)
    (F : SimplicialPresheafDiagram (coherentRealization.obj C))
    [∀ b, (F.presheaf.value b).KanComplex]
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor I).obj F)
    (hm : RightFibrationPointwiseEquivalence m) :
    List.TFAE [∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationEnrichedRepresentingMap F s (p.app (op ⦋0⦌) x)
          (rightFibrationClassifiedPoint p x F m))),
      SimplicialMap.IsHFinal x, contravariantHEquivalences C (rightFibrationPointInclusion p x)] := by
  tfae_have 1 ↔ 2 :=
    (isFinal_iff_isIso_rightFibrationEnrichedRepresentingMap p hp x F m hm).symm.trans
      (SimplicialMap.isHFinal_iff_isFinal x).symm
  tfae_have 2 ↔ 3 := isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion p hp x
  tfae_finish

end ClassifiedPoint

end EnrichedAction

end CoherentClassification

section SpacesClassifier

open CategoryTheory.EnrichedCategory MonoidalCategory
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped MonoidalCategory

variable {E S : SSet.{u + 1}}

local notation "R" => coherentRealization
local notation "vtx" => coherentRealizationObjectsIso
local notation "I" => 𝟙 (coherentRealization.obj S)

/-- The actual pointed pullback of an opposite spaces-valued presheaf. -/
abbrev rightFibrationClassifierPullback (b : S ⟶ spaces.{u}.op) : Over S :=
  Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b)

/-- The coherent presheaf of the actual spaces-valued diagram. Its action is
composition with the image of each coherent Hom under the label of that diagram. -/
abbrev rightFibrationClassifierPresheaf (b : S ⟶ spaces.{u}.op) :
    SimplicialPresheafDiagram (coherentRealization.obj S) :=
  ⟨enrichedHomPresheaf (coherentOppositeSpacesLabel b) coherentOppositeSpacesPoint⟩

/-- The label is adjoint to the given spaces diagram under the nerve
identifications for opposite spaces and the lifted enrichment. -/
theorem rightFibrationClassifierLabel_adjunct (b : S ⟶ spaces.{u}.op) :
    (coherentRealizationAdjunction.homEquiv S _) (coherentOppositeSpacesLabel b) =
      b ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).inv :=
  Equiv.apply_symm_apply _ _

/-- Identify the value of the coherent presheaf with the actual Kan complex
selected by the classifier, lifted to the universe of the base. -/
abbrev rightFibrationClassifierValueIso (b : S ⟶ spaces.{u}.op) (s : coherentRealization.obj S) :=
  coherentPointedRepresentableValueIso ((coherentOppositeSpacesLabel b).obj s)

set_option backward.isDefEq.respectTransparency false in
private theorem classifierPresheaf_kan (b : S ⟶ spaces.{u}.op) (s : coherentRealization.obj S) :
    ((rightFibrationClassifierPresheaf b).presheaf.value s).KanComplex := by
  let e := rightFibrationClassifierValueIso b s
  let K := (show KanCat.{u}ᵒᵖ from (coherentOppositeSpacesLabel b).obj s).unop
  let : ((SSet.uliftFunctor.{u + 1, u}).obj K.obj).KanComplex :=
    (kanComplex_ulift_iff K.obj).2 K.property
  have : Fibration e.hom := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((fibrations SSet.{u + 1}).of_isIso _)
  exact isFibrant_of_fibration e.hom

/-- The coherent unstraightening of the presheaf of `b` is the literal
pointed pullback of `b`, with its original projection to `S`. -/
def rightFibrationClassifierIso (b : S ⟶ spaces.{u}.op) :
    (coherentUnstraighteningFunctor I).obj (rightFibrationClassifierPresheaf b) ≅
      rightFibrationClassifierPullback b :=
  coherentHomUnstraighteningIso I (coherentOppositeSpacesLabel b) coherentOppositeSpacesPoint ≪≫
    eqToIso (congrArg (fun φ ↦ coherentUnstraightening φ coherentOppositeSpacesPoint)
      (Category.id_comp (coherentOppositeSpacesLabel b))) ≪≫
    (coherentRepresentableUnstraighteningIso (coherentOppositeSpacesLabel b)
      coherentOppositeSpacesPoint).symm ≪≫ coherentPointedRightUnstraighteningIso b

private theorem rightFibrations_classifierPullback (b : S ⟶ spaces.{u}.op) :
    rightFibrations (rightFibrationClassifierPullback b).hom :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)

/-- Transport the given classifying map to the coherent unstraightening. -/
abbrev rightFibrationClassifierComparison {p : E ⟶ S} {b : S ⟶ spaces.{u}.op}
    (f : Over.mk p ⟶ rightFibrationClassifierPullback b) :=
  f ≫ (rightFibrationClassifierIso b).inv

private theorem classifierComparison_pointwise {p : E ⟶ S} (hp : rightFibrations p)
    {b : S ⟶ spaces.{u}.op} (f : Over.mk p ⟶ rightFibrationClassifierPullback b)
    (hf : contravariantHEquivalences S f) :
    RightFibrationPointwiseEquivalence (rightFibrationClassifierComparison f) := by
  let e := rightFibrationClassifierIso b
  have he : IsIso e.inv.left := ((Over.forget S).mapIso e).isIso_inv
  have hq : rightFibrations ((coherentUnstraighteningFunctor I).obj
      (rightFibrationClassifierPresheaf b)).hom :=
    (rightFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso e) (Iso.refl _)
      (by simpa using e.hom.w))).2 (rightFibrations_classifierPullback b)
  exact rightFibrationPointwiseEquivalence_of_contravariantHEquivalences _ hp hq
    (contravariantHEquivalences_of_comp hf
      (contravariantHEquivalences_of_rlp_monomorphisms e.inv (MorphismProperty.rlp_of_isIso _ _)))

/-- The selected point of the actual presheaf at the image of the original vertex. -/
abbrev rightFibrationClassifierPoint {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}.op}
    (f : Over.mk p ⟶ rightFibrationClassifierPullback b) :=
  rightFibrationClassifiedPoint p x (rightFibrationClassifierPresheaf b) (rightFibrationClassifierComparison f)

/-- The selected point in the classifier's lifted Kan value. -/
def rightFibrationClassifierValuePoint {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}.op}
    (f : Over.mk p ⟶ rightFibrationClassifierPullback b) :=
  rightFibrationClassifierPoint x f ≫
    (rightFibrationClassifierValueIso b (vertex R vtx (p.app (op ⦋0⦌) x))).hom

/-- The actual comparison from the classifier's lifted Kan value to the strict
fiber of its pointed pullback. -/
def rightFibrationClassifierFiberComparison (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) :=
  let e := rightFibrationClassifierIso b
  let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  (rightFibrationClassifierValueIso b (vertex R vtx s)).inv ≫
    coherentUnstraighteningFunctorFiberComparison I (rightFibrationClassifierPresheaf b) s ≫
    vertexFiberMap _ _ e.hom.left e.hom.w v

set_option backward.isDefEq.respectTransparency false in
/-- The actual Kan value and the strict fiber of the pointed pullback are
identified by the comparison in the Kan homotopy category. -/
theorem isIso_rightFibrationClassifierFiberComparison (b : S ⟶ spaces.{u}.op)
    (s : S _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (rightFibrationClassifierFiberComparison b s)) := by
  let := classifierPresheaf_kan b
  let e := rightFibrationClassifierIso b
  let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  let j := vertexFiberMap _ _ e.hom.left e.hom.w v
  have hj : j = ((Over.pullback v).mapIso e).hom.left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso j := hj ▸ (((Over.pullback v) ⋙ Over.forget _).mapIso e).isIso_hom
  let i := coherentUnstraighteningFunctorFiberComparison I (rightFibrationClassifierPresheaf b) s
  have : IsIso (toKanHomotopyCategory.map i) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (coherentUnstraighteningFunctorFiberComparison_homotopyInverse I
          (rightFibrationClassifierPresheaf b) s))
  change IsIso (toKanHomotopyCategory.map
    ((rightFibrationClassifierValueIso b (vertex R vtx s)).inv ≫ i ≫ j))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The point of the classifier represents exactly the class of the original
vertex in the strict fiber, transported by the given map of right fibrations. -/
theorem rightFibrationClassifierValuePoint_comp_fiberComparison
    {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}.op}
    (f : Over.mk p ⟶ rightFibrationClassifierPullback b) :
    toKanHomotopyCategory.map (rightFibrationClassifierValuePoint x f ≫
      rightFibrationClassifierFiberComparison b (p.app (op ⦋0⦌) x)) =
    toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 1}) ≫
      pullback.lift (SSet.const x ≫ f.left) (𝟙 _) (by
        rw [Category.assoc, f.w, SSet.const_comp, Category.id_comp]
        rfl)) := by
  let := classifierPresheaf_kan b
  let e := rightFibrationClassifierIso b
  let m := rightFibrationClassifierComparison f
  let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const (p.app (op ⦋0⦌) x)
  let j := vertexFiberMap _ _ e.hom.left e.hom.w v
  have hm : m ≫ e.hom = f := by simp [m, e, rightFibrationClassifierComparison]
  have h := rightFibrationClassifiedPoint_comp_fiberComparison p x
    (rightFibrationClassifierPresheaf b) m
  have hLift :
      pullback.lift (SSet.const x ≫ m.left) (𝟙 _) (by
        rw [Category.assoc, m.w, SSet.const_comp, Category.id_comp]
        rfl) ≫ j =
      pullback.lift (SSet.const x ≫ f.left) (𝟙 _) (by
        rw [Category.assoc, f.w, SSet.const_comp, Category.id_comp]
        rfl) := by
    apply pullback.hom_ext
    · simp only [j, Category.assoc, vertexFiberMap, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact congrArg (fun k ↦ SSet.const x ≫ k.left) hm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold rightFibrationClassifierValuePoint rightFibrationClassifierFiberComparison
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change toKanHomotopyCategory.map (_ ≫ _ ≫ j) = _
  rw [← Category.assoc, Functor.map_comp, h, ← Functor.map_comp, Category.assoc, hLift]

/-- The map in the representability criterion applies the original classifier
to the coherent Hom, composes with the selected point, and evaluates on the
one-point space to give the actual value of the classifier. -/
def rightFibrationClassifierRepresentingMap {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}.op} (f : Over.mk p ⟶ rightFibrationClassifierPullback b)
    (s : S _⦋0⦌) :=
  rightFibrationEnrichedRepresentingMap (rightFibrationClassifierPresheaf b) s
      (p.app (op ⦋0⦌) x) (rightFibrationClassifierPoint x f) ≫
    (rightFibrationClassifierValueIso b (vertex R vtx s)).hom

set_option backward.isDefEq.respectTransparency false in
/-- On every coherent Hom simplex, the representing map acts by the original
label of the spaces-valued presheaf followed by enriched composition at the
selected point. -/
theorem rightFibrationClassifierRepresentingMap_eq_action {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}.op} (f : Over.mk p ⟶ rightFibrationClassifierPullback b) (s : S _⦋0⦌) :
    let a := vertex R vtx s
    let c := vertex R vtx (p.app (op ⦋0⦌) x)
    let L := coherentOppositeSpacesLabel b
    rightFibrationClassifierRepresentingMap x f s =
      (ρ_ _).inv ≫ (a ⟶[SSet.{u + 1}] c) ◁ rightFibrationClassifierPoint x f ≫
        L.map a c ▷ (L.obj c ⟶[SSet.{u + 1}] coherentOppositeSpacesPoint) ≫
        eComp SSet.{u + 1} (L.obj a) (L.obj c) coherentOppositeSpacesPoint ≫
        (rightFibrationClassifierValueIso b a).hom := by
  dsimp only
  unfold rightFibrationClassifierRepresentingMap rightFibrationEnrichedRepresentingMap
  rw [enrichedHomPresheaf_action]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 4.4.4.5.** For the actual presheaf `b` classifying
`p` over the given base, representability by the image of `x` with its
selected component, finality of `x`, and contravariant equivalence of the
inclusion of `x` are equivalent. -/
theorem representableRightFibration_tfae [S.Quasicategory]
    (p : E ⟶ S) (hp : rightFibrations p) (x : E _⦋0⦌)
    (b : S ⟶ spaces.{u}.op) (f : Over.mk p ⟶ rightFibrationClassifierPullback b)
    (hf : contravariantHEquivalences S f) :
    List.TFAE [∀ s : S _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap x f s)),
      SimplicialMap.IsHFinal x, contravariantHEquivalences S (rightFibrationPointInclusion p x)] := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration p
  let := classifierPresheaf_kan b
  tfae_have 1 ↔ 2 := by
    rw [SimplicialMap.isHFinal_iff_isFinal,
      isFinal_iff_isIso_rightFibrationEnrichedRepresentingMap p hp x
        (rightFibrationClassifierPresheaf b) (rightFibrationClassifierComparison f)
        (classifierComparison_pointwise hp f hf)]
    apply forall_congr'
    intro s
    rw [rightFibrationClassifierRepresentingMap, Functor.map_comp, isIso_comp_right_iff]
  tfae_have 2 ↔ 3 := isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion p hp x
  tfae_finish

/-- The literal pullback of the ambient universal Cartesian fibration along
the given spaces-valued classifier, viewed in the original slice. -/
abbrev rightFibrationAmbientClassifierPullback (b : S ⟶ spaces.{u}.op) : Over S :=
  (Over.pullback (b ≫ spacesOppositeToAmbient.{u})).obj ambientUniversalProjection.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Over the original base, the ambient universal pullback of §3.3.2 is
isomorphic to the pointed pullback of the same classifying diagram. -/
def rightFibrationAmbientClassifierIso (b : S ⟶ spaces.{u}.op) :
    rightFibrationAmbientClassifierPullback b ≅ rightFibrationClassifierPullback b := by
  let q := SSet.opFunctor.map pointedSpacesProjection.{u}
  have w : pullback.fst q (𝟙 _) ≫ q = pullback.snd q (𝟙 _) :=
    (pullback.condition (f := q) (g := 𝟙 _)).trans (Category.comp_id _)
  let e : ambientUniversalRestriction.{u} ≅ Over.mk q :=
    ambientUniversalRestrictionIso ≪≫ coherentPointedRightUnstraighteningIso (𝟙 _) ≪≫
      Over.isoMk (asIso (pullback.fst q (𝟙 _))) w
  exact (Over.pullbackComp b spacesOppositeToAmbient).app ambientUniversalProjection ≪≫
    (Over.pullback b).mapIso e

/-- The three clauses for a presheaf classifying the original fibration by
the ambient universal Cartesian fibration of HTT §3.3.2. The isomorphism of
pullbacks transports the original comparison into the pointed model. -/
theorem representableRightFibration_ambient_tfae [S.Quasicategory]
    (p : E ⟶ S) (hp : rightFibrations p) (x : E _⦋0⦌) (b : S ⟶ spaces.{u}.op)
    (f : Over.mk p ⟶ rightFibrationAmbientClassifierPullback b)
    (hf : contravariantHEquivalences S f) :
    List.TFAE [∀ s : S _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap x (f ≫ (rightFibrationAmbientClassifierIso b).hom) s)),
      SimplicialMap.IsHFinal x, contravariantHEquivalences S (rightFibrationPointInclusion p x)] := by
  let e := rightFibrationAmbientClassifierIso b
  have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  exact representableRightFibration_tfae p hp x b (f ≫ e.hom)
    (contravariantHEquivalences_of_comp hf (contravariantHEquivalences_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ _)))

/-- The three clauses with the original categorical equivalence to the ambient
classifying pullback as supplied by the definition of classification. -/
theorem representableRightFibration_ambient_tfae_of_categoricalEquivalence [S.Quasicategory]
    (p : E ⟶ S) (hp : rightFibrations p) (x : E _⦋0⦌) (b : S ⟶ spaces.{u}.op)
    (f : Over.mk p ⟶ rightFibrationAmbientClassifierPullback b)
    (hf : SimplicialMap.IsCategoricalEquivalence f.left) :
    List.TFAE [∀ s : S _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap x (f ≫ (rightFibrationAmbientClassifierIso b).hom) s)),
      SimplicialMap.IsHFinal x, contravariantHEquivalences S (rightFibrationPointInclusion p x)] := by
  apply representableRightFibration_ambient_tfae p hp x b f
  rw [contravariantHEquivalences_iff]
  apply covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence
  exact (SSet.categoricalEquivalences_op_iff _).2 hf.categoricalEquivalences

end SpacesClassifier

end

end HigherToposTheory
