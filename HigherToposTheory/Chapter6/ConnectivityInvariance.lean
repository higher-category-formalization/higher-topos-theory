module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Connectivity is invariant under equivalence

Let `f` and `f'` be morphisms of a quasicategory `C` which are equivalent as objects of
`Fun(Δ¹, C)`. Then `f` is `n`-connective in the sense of
[HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679) exactly when
`f'` is. The book uses this without comment. Here connectivity is defined by actual data (a Čech
nerve, a cotensor by a sphere and a `0`-truncation in a slice), so there is something to check.

* `isNConnective_iff_of_areHomotopic`: the statement above. No hypothesis on `C` is needed besides
  being a quasicategory.
* `isTruncatedMorphism_iff_of_areHomotopic`: the same for `k`-truncated morphisms.
* `areHomotopic_of_commSq`: a square in the homotopy category whose vertical maps are isomorphisms
  makes its horizontal edges equivalent in `Fun(Δ¹, C)`.
* `isNConnective_iff_of_commSq`, `isNConnective_iff_of_isFinal`: the resulting forms of invariance.
  By the second one, connectivity of an object, that is, of a morphism to a final object, depends
  only on the equivalence class of the object.

For effective epimorphisms the statement is `isEffectiveEpimorphism_iff_of_areHomotopic`. For the
homotopy groups, an equivalence `f ≃ f'` is an edge of `Fun(J, C)`, where `J` is the nerve of the
walking isomorphism. The two evaluations `Fun(J, C) ⟶ C` are trivial Kan fibrations and send this
edge to `f` and to `f'`. So they induce trivial Kan fibrations on the slices over its target, and
these detect triviality of homotopy groups (`hasTrivialHomotopyGroup_iff_of_trivialKanFibration`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge arrowVertexOfEdge_eq
  homMk_evaluatedEdge_arrowVertexOfEdge)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (comparison comparison_full
  comparison_reflectsIsomorphisms)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Homotopy groups -/

/-- A trivial Kan fibration preserves and detects triviality of the homotopy groups of a
morphism. -/
theorem hasTrivialHomotopyGroup_overcategoryVertex_map_iff {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : trivialKanFibrations F) {x y : C _⦋0⦌} (f : Edge x y)
    (n : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex f) n ↔
      HasTrivialHomotopyGroup (overcategoryVertex (f.map F)) n := by
  let := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let := quasicategory_simplicialOvercategory
    (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)
  have h := hasTrivialHomotopyGroup_iff_of_trivialKanFibration
    ((isRightFibration_of_trivialKanFibrations hF).trivialKanFibrations_pointSliceMap y)
    (overcategoryVertex f) n
  rwa [pointSliceMap_overcategoryVertex] at h

/-- For a quasicategory `C`, evaluation of a coherent isomorphism in `C` at one of its two objects
is a trivial Kan fibration. -/
private theorem trivialKanFibrations_coherentIsoEvaluation (C : SSet.{u}) [C.Quasicategory]
    (v : coherentIso.{u} _⦋0⦌) : trivialKanFibrations (coherentIsoEvaluation C v) := by
  let c : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const v
  let : Mono c := stdSimplex.isTerminalObj₀.mono_from c
  let : ((ihom (Δ[0] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have hc : coherentIsoEvaluation C v = (pre c).app C ≫ (pointIhomIso C).hom := by
    rw [← Category.id_comp ((pre c).app C ≫ (pointIhomIso C).hom)]
    rfl
  rw [hc]
  refine trivialKanFibrations.comp_mem _ _ ?_ (trivialKanFibrations.of_isIso _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono c C),
    (categoricalEquivalences_iff_pre c).1 (coherentIso_endpoint_categoricalEquivalence v) C⟩

/-- Triviality of the homotopy groups depends only on the underlying simplex of an edge. -/
private theorem hasTrivialHomotopyGroup_iff_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'} (h : f.edge = g.edge) (n : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex f) n ↔
      HasTrivialHomotopyGroup (overcategoryVertex g) n := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← g.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl := Edge.ext h
  rfl

/-- **Invariance of homotopy groups.** Let `f` and `g` be equivalent in `Fun(Δ¹, C)`. Then the
homotopy group of `f` in degree `n` is trivial exactly when the one of `g` is. -/
theorem hasTrivialHomotopyGroup_overcategoryVertex_iff_of_areHomotopic {C : SSet.{u}}
    [C.Quasicategory] {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) (n : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex f) n ↔
      HasTrivialHomotopyGroup (overcategoryVertex g) n := by
  obtain ⟨a, h₀, h₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : ((ihom coherentIso.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let e := Edge.mk' (SSet.yonedaEquiv a)
  have key (v : coherentIso.{u} _⦋0⦌) := hasTrivialHomotopyGroup_overcategoryVertex_map_iff
    (trivialKanFibrations_coherentIsoEvaluation C v) e n
  have he (v : coherentIso.{u} _⦋0⦌) : (e.map (coherentIsoEvaluation C v)).edge =
      SSet.yonedaEquiv (a ≫ coherentIsoEvaluation C v) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine (hasTrivialHomotopyGroup_iff_of_edge_eq ?_ n).trans
    ((key coherentIso.x₀).symm.trans ((key coherentIso.x₁).trans
      (hasTrivialHomotopyGroup_iff_of_edge_eq ?_ n)))
  · rw [he, h₀, Equiv.apply_symm_apply]
  · rw [he, h₁, Equiv.apply_symm_apply]

/-! ### Truncated morphisms -/

private theorem isTruncatedMorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'} (h : f.edge = g.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← g.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl := Edge.ext h
  rfl

/-- **Invariance of truncated morphisms.** Morphisms which are equivalent in `Fun(Δ¹, C)` are
`k`-truncated at the same time. -/
theorem isTruncatedMorphism_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain ⟨a, h₀, h₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : ((ihom coherentIso.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let e := Edge.mk' (SSet.yonedaEquiv a)
  have key (v : coherentIso.{u} _⦋0⦌) := (isRightFibration_of_trivialKanFibrations
    (trivialKanFibrations_coherentIsoEvaluation C v)).isTruncatedMorphism_map_iff k e
  have he (v : coherentIso.{u} _⦋0⦌) : (e.map (coherentIsoEvaluation C v)).edge =
      SSet.yonedaEquiv (a ≫ coherentIsoEvaluation C v) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine (isTruncatedMorphism_iff_of_edge_eq ?_).trans
    ((key coherentIso.x₀).symm.trans ((key coherentIso.x₁).trans
      (isTruncatedMorphism_iff_of_edge_eq ?_)))
  · rw [he, h₀, Equiv.apply_symm_apply]
  · rw [he, h₁, Equiv.apply_symm_apply]

/-! ### Connectivity -/

/-- **Invariance of connectivity.** Morphisms which are equivalent in `Fun(Δ¹, C)` are
`n`-connective together, for every `n` from `-1` to `∞`. -/
theorem isNConnective_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ IsNConnective n g := by
  cases n with
  | bot => rfl
  | coe n =>
    exact and_congr (isEffectiveEpimorphism_iff_of_areHomotopic h) (forall₂_congr fun k _ ↦
      hasTrivialHomotopyGroup_overcategoryVertex_iff_of_areHomotopic h k)

/-- Isomorphisms of arrows in a category, up to equalities of the endpoints. -/
private theorem nonempty_arrowIso_of_eq {D : Type*} [Category* D] {a b a' b' x y x' y' : D}
    {ha : a = x} {hb : y = b} {ha' : a' = x'} {hb' : y' = b'} {p : a ⟶ b} {p' : a' ⟶ b'}
    {f : x ⟶ y} {g : x' ⟶ y'} (hp : p = eqToHom ha ≫ f ≫ eqToHom hb)
    (hp' : p' = eqToHom ha' ≫ g ≫ eqToHom hb') (i : x ≅ x') (j : y ≅ y')
    (w : f ≫ j.hom = i.hom ≫ g) : Nonempty (Arrow.mk p ≅ Arrow.mk p') := by
  subst ha hb ha' hb' hp hp'
  exact ⟨Arrow.isoMk i j (by simpa using w.symm)⟩

/-- Let `f` and `g` be the horizontal edges of a commutative square in the homotopy category of `C`
whose vertical maps are isomorphisms. Then `f` and `g` are equivalent in `Fun(Δ¹, C)`. -/
theorem areHomotopic_of_commSq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y')
    (w : HomotopyCategory.homMk f ≫ j.hom = i.hom ≫ HomotopyCategory.homMk g) :
    AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge) := by
  let F := comparison C
  let : F.Full := comparison_full C
  let : F.ReflectsIsomorphisms := comparison_reflectsIsomorphisms C
  let v := arrowVertexOfEdge f
  let v' := arrowVertexOfEdge g
  have hv : v = SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm f.edge) :=
    arrowVertexOfEdge_eq f
  have hv' : v' = SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm g.edge) :=
    arrowVertexOfEdge_eq g
  obtain ⟨k⟩ : Nonempty (F.obj (HomotopyCategory.mk v) ≅ F.obj (HomotopyCategory.mk v')) :=
    nonempty_arrowIso_of_eq (homMk_evaluatedEdge_arrowVertexOfEdge f)
      (homMk_evaluatedEdge_arrowVertexOfEdge g) i j w
  have hk : IsIso (F.preimage k.hom) := by
    have : IsIso (F.map (F.preimage k.hom)) := by
      rw [F.map_preimage]
      infer_instance
    exact isIso_of_reflects_iso _ F
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← hv, ← hv']
  exact ⟨@asIso _ _ _ _ (F.preimage k.hom) hk⟩

/-- Connectivity is invariant under isomorphisms of arrows of the homotopy category. -/
theorem isNConnective_iff_of_commSq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y')
    (w : HomotopyCategory.homMk f ≫ j.hom = i.hom ≫ HomotopyCategory.homMk g)
    (n : WithBot (WithTop ℕ)) : IsNConnective n f ↔ IsNConnective n g :=
  isNConnective_iff_of_areHomotopic (areHomotopic_of_commSq i j w) n

/-- **Connectivity of objects is invariant under equivalence.** Let `x` and `x'` be equivalent
objects, and let `f` and `f'` be any morphisms from them to final objects. Then `f` is
`n`-connective exactly when `f'` is. -/
theorem isNConnective_iff_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x x' t t' : C _⦋0⦌}
    (ht : IsFinal C t) (ht' : IsFinal C t') (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (f : Edge x t) (f' : Edge x' t') (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ IsNConnective n f' := by
  obtain ⟨h⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨h'⟩ := ((SimplicialMap.isHFinal_iff_isFinal t').2 ht').isTerminal_homotopyCategory
  exact isNConnective_iff_of_commSq i (h.uniqueUpToIso h') (h'.hom_ext _ _) n

end

end HigherToposTheory
