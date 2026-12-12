module

public import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import all HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# The ordinary arrows of geometric homotopy enrichment

For essential surjectivity in HTT Definition 1.2.10.1 (p. 43), we need the
ordinary arrows of hC. We compute the maps out of the unit in the geometric
localization from [§1.1.4, p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).

A path identifies the corresponding point maps after localization, since
the constant self-map of the interval is a weak homotopy equivalence.
Conversely, the path-component functor detects which points can be identified.
Every map out of the localized point is represented by a point. For this
last assertion we induct on structured arrows, using surjectivity on
components when passing through a formal inverse.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Topology unitInterval

universe u v w

namespace HigherToposTheory
noncomputable section

variable {X Y : CompactlyGeneratedWeakHausdorff.{u}}

/-- A point as a map out of the tensor unit of CG. -/
@[expose] def cgPointMap (x : X.obj) : cgPoint ⟶ X :=
  cgHom (ContinuousMap.const _ x)

/-- Apply the given morphism to path components. -/
@[expose] def cgComponents : CompactlyGeneratedWeakHausdorff.{u} ⥤ Type u where
  obj X := ZerothHomotopy X.obj
  map f := ↾(zerothHomotopyMap (cgContinuousMap f))
  map_id X := by
    ext a
    exact zerothHomotopyMap_id a
  map_comp f g := by
    ext a
    induction a with | mk _ => rfl

/-- Unpack the geometric condition on a morphism of CG spaces. -/
theorem cgWeakEquivalences_iff (f : X ⟶ Y) :
    cgWeakEquivalences f ↔ IsWeakHomotopyEquivalence (cgContinuousMap f) := Iff.rfl

/-- Path components send every geometric weak homotopy equivalence to a bijection. -/
theorem cgWeakEquivalences_invertedBy_components :
    cgWeakEquivalences.{u}.IsInvertedBy cgComponents :=
  fun _ _ _ h ↦ (isIso_iff_bijective _).2 h.1

open TopologicalCategory (intervalCG intervalMap)

private theorem intervalGroups (x : ULift.{u} I) (n : ℕ) :
    Subsingleton (π_ (n + 1) (ULift.{u} I) x) := by
  constructor
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  apply Quotient.sound
  exact ⟨{
    toFun := fun t ↦ ULift.up (Set.Icc.convexComb (a t.2).down (b t.2).down t.1)
    continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb_prod.comp
      ((continuous_uliftDown.comp (a.val.continuous.comp continuous_snd)).prodMk
        ((continuous_uliftDown.comp (b.val.continuous.comp continuous_snd)).prodMk continuous_fst)))
    map_zero_left := fun t ↦ congrArg ULift.up (Set.Icc.convexComb_zero (a t).down (b t).down)
    map_one_left := fun t ↦ congrArg ULift.up (Set.Icc.convexComb_one (a t).down (b t).down)
    prop' := by
      intro t s hs
      change ULift.up (Set.Icc.convexComb (a s).down (b s).down t) = a s
      rw [GenLoop.boundary a s hs, GenLoop.boundary b s hs, Set.Icc.convexComb_eq] }⟩

private abbrev collapse : intervalCG.{u} ⟶ intervalCG.{u} := cgHom (ContinuousMap.const _ (ULift.up 0))

private theorem intervalCollapseWeak : cgWeakEquivalences collapse.{u} := by
  constructor
  · have : Subsingleton (ZerothHomotopy intervalCG.{u}.obj) := by
      constructor
      intro a b
      induction a with
      | mk a =>
        induction b with
        | mk b =>
          exact ZerothHomotopy.sound {
            toFun := fun t ↦ ULift.up (Set.Icc.convexComb a.down b.down t)
            continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb _ _)
            source' := congrArg ULift.up (Set.Icc.convexComb_zero _ _)
            target' := congrArg ULift.up (Set.Icc.convexComb_one _ _) }
    have : Nonempty (ZerothHomotopy intervalCG.{u}.obj) := ⟨.mk (ULift.up 0)⟩
    exact Function.bijective_of_subsingleton' (zerothHomotopyMap (cgContinuousMap collapse))
  · intro x n
    have : Subsingleton (π_ (n + 1) intervalCG.{u}.obj x) := intervalGroups x n
    have : Subsingleton (π_ (n + 1) intervalCG.{u}.obj (cgContinuousMap collapse x)) :=
      intervalGroups (cgContinuousMap collapse x) n
    exact Function.bijective_of_subsingleton' (homotopyGroupMap (cgContinuousMap collapse) x n)

variable {D : Type v} [Category.{w} D] (L : CompactlyGeneratedWeakHausdorff.{u} ⥤ D)
  [L.IsLocalization cgWeakEquivalences]

private theorem map_endpoints :
    L.map (cgPointMap (X := intervalCG.{u}) (ULift.up 0)) =
    L.map (cgPointMap (X := intervalCG.{u}) (ULift.up 1)) := by
  have : IsIso (L.map collapse.{u}) := Localization.inverts L cgWeakEquivalences _ intervalCollapseWeak
  rw [← cancel_mono (L.map collapse), ← L.map_comp, ← L.map_comp]
  rfl

/-- Localized point maps agree precisely for points in the same path component. -/
theorem localizedPoint_eq_iff (x y : X.obj) :
    L.map (cgPointMap (X := X) x) = L.map (cgPointMap (X := X) y) ↔ Joined x y := by
  constructor
  · intro h
    have e := AreEqualizedByLocalization.mk cgWeakEquivalences _ _ L h
    have q := e.map_eq_of_isInvertedBy cgComponents cgWeakEquivalences_invertedBy_components
    exact Quotient.exact (CategoryTheory.congr_fun q (ZerothHomotopy.mk PUnit.unit))
  · rintro ⟨p⟩
    have h := congrArg (fun k ↦ k ≫ L.map (intervalMap (X := X) p)) (map_endpoints L)
    change _ ≫ _ = _ ≫ _ at h
    rw [← L.map_comp, ← L.map_comp] at h
    change L.map (cgPointMap (X := X) (p 0)) = L.map (cgPointMap (X := X) (p 1)) at h
    rwa [p.source, p.target] at h

private theorem point_surjective (X : CompactlyGeneratedWeakHausdorff.{u}) :
    Function.Surjective (fun x : X.obj ↦ L.map (cgPointMap (X := X) x)) := by
  intro g
  let P : StructuredArrow (L.obj cgPoint) L → Prop :=
    fun a ↦ ∃ x : a.right.obj, L.map (cgPointMap (X := a.right) x) = a.hom
  refine Localization.induction_structuredArrow L cgWeakEquivalences P ?_ ?_ ?_
    (StructuredArrow.mk g)
  · exact ⟨PUnit.unit, L.map_id cgPoint⟩
  · intro A B f h ⟨a, ha⟩
    change L.map (cgPointMap (X := A) a) = h at ha
    refine ⟨cgContinuousMap f a, ?_⟩
    exact (L.map_comp (cgPointMap (X := A) a) f).trans (congrArg (· ≫ L.map f) ha)
  · intro A B f hf h ⟨b, hb⟩
    change L.map (cgPointMap (X := B) b) = h at hb
    obtain ⟨u, hu⟩ := hf.1.2 (.mk b)
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective u
    refine ⟨a, ?_⟩
    have e := (localizedPoint_eq_iff (X := B) L (cgContinuousMap f a) b).2 (Quotient.exact hu)
    symm
    apply ((Localization.isoOfHom L cgWeakEquivalences f hf).comp_inv_eq).2
    exact hb.symm.trans (e.symm.trans (L.map_comp (cgPointMap (X := A) a) f))

/-- The arrows from the localized point are exactly the path components. -/
@[expose] def localizedPointEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) :
    ZerothHomotopy X.obj ≃ (L.obj cgPoint ⟶ L.obj X) :=
  Equiv.ofBijective
    (ZerothHomotopy.lift (fun x ↦ L.map (cgPointMap (X := X) x))
      (fun x y p ↦ (localizedPoint_eq_iff (X := X) L x y).2 ⟨p⟩)) (by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
      intro h
      exact Quotient.sound ((localizedPoint_eq_iff (X := X) L x y).1 h)
    · intro f
      obtain ⟨x, rfl⟩ := point_surjective L X f
      exact ⟨.mk x, rfl⟩)

/-- The comparison sends a point to its actual image under localization. -/
theorem localizedPointEquiv_mk (X : CompactlyGeneratedWeakHausdorff.{u}) (x : X.obj) :
    localizedPointEquiv L X (.mk x) = L.map (cgPointMap (X := X) x) := rfl

/-- The comparison respects the map on components induced by every CG morphism. -/
theorem localizedPointEquiv_naturality (f : X ⟶ Y) (x : ZerothHomotopy X.obj) :
    localizedPointEquiv L Y (zerothHomotopyMap (cgContinuousMap f) x) =
      localizedPointEquiv L X x ≫ L.map f := by
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact L.map_comp (cgPointMap (X := X) a) f

/-- The form used on the hom objects of geometric homotopy enrichment. -/
abbrev geometricUnitHomEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) :
    ZerothHomotopy X.obj ≃
      (𝟙_ GeometricHomotopyCategory.{u} ⟶ toGeometricHomotopyCategory.obj X) :=
  localizedPointEquiv toGeometricHomotopyCategory X

/-- On a map out of the CG unit this comparison uses the monoidal unit
constraint followed by localization, as in the transported enrichment. -/
theorem geometricUnitHomEquiv_apply (p : cgPoint ⟶ X) :
    geometricUnitHomEquiv X (.mk (cgContinuousMap p PUnit.unit)) =
      Functor.LaxMonoidal.ε toGeometricHomotopyCategory ≫ toGeometricHomotopyCategory.map p := by
  have e : cgPointMap (X := X) (cgContinuousMap p PUnit.unit) = p := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro a
    cases a
    rfl
  change localizedPointEquiv toGeometricHomotopyCategory X _ =
    𝟙 _ ≫ toGeometricHomotopyCategory.map p
  rw [localizedPointEquiv_mk, e, Category.id_comp]

end
end HigherToposTheory
