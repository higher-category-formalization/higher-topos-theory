module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.RealizationSmallFibers
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# Essentially small homotopy fibers of the map to a geometric realization

In §6.3.5 of HTT, "essentially small" means "equivalent to a small space": for spaces of the
larger universe `Ŝ = spaces.{u + 1}`, it is `IsEssentiallySmallSpace.{u}`. The last step of the
proof of [HTT Lemma 6.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=651)
(April 9, 2017, printed pp. 633–635) applies
[HTT Lemma 6.3.5.27](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=649) in this sense:
the map `G₀(U) → G'(U)` from the space of degree zero of a simplicial object of `Ŝ` to its
geometric realization has essentially small homotopy fibers, because the components of the
`Gₙ(U)` are essentially small and the maps `Gₙ(U) → Gₘ(U)` have essentially small homotopy
fibers.

Lemma 6.3.5.27 is formalized for an arbitrary uncountable regular cardinal `κ`
(`hasEssentiallyCardinalSmallFibers_geometricRealization`). This module takes for `κ` the
cardinal `Cardinal.univ.{u, u + 1}` of the universe `u` and identifies the resulting notions with
essential smallness.

## Main results

- `hasCardinalLT_univ_iff_small`, `isKappaSmall_univ_iff`: fewer than `Cardinal.univ.{u, u + 1}`
  elements, or nondegenerate simplices, means `u`-small, or degreewise `u`-small.
- `isEssentiallyCardinalSmallSpace_univ_iff`: a space of `spaces.{u + 1}` is essentially
  `Cardinal.univ.{u, u + 1}`-small if and only if it is essentially `u`-small.
- `hasEssentiallyCardinalSmallFibers_univ_iff`: a morphism of `spaces.{u + 1}` has essentially
  `Cardinal.univ.{u, u + 1}`-small homotopy fibers if and only if its homotopy fibers are
  essentially `u`-small.
- `hasEssentiallySmallFibers_geometricRealization`: Lemma 6.3.5.27 for essentially `u`-small
  spaces, in the form used in the proof of Lemma 6.3.5.15.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The universe cardinal `Cardinal.univ.{u, u + 1}` is regular. -/
theorem isRegular_univ : (Cardinal.univ.{u, u + 1}).IsRegular :=
  Cardinal.IsInaccessible.univ.isRegular

/-- A type of the universe `u + 1` has fewer than `Cardinal.univ.{u, u + 1}` elements if and only
if it is `u`-small. -/
theorem hasCardinalLT_univ_iff_small (α : Type (u + 1)) :
    HasCardinalLT α Cardinal.univ.{u, u + 1} ↔ Small.{u} α := by
  rw [Cardinal.small_iff_lift_mk_lt_univ, HasCardinalLT, Cardinal.lift_id, Cardinal.lift_id]

private theorem hasCardinalLT_simplices_univ {X : SSet.{u + 1}}
    (hX : IsKappaSmall X Cardinal.univ.{u, u + 1}) (n : ℕ) :
    HasCardinalLT (X _⦋n⦌) Cardinal.univ.{u, u + 1} := by
  have : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩
  have hκ := isRegular_univ.{u}.aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) _ hX
    (fun _ ↦ hasCardinalLT_of_finite _ _ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem isKappaSmall_univ_of_degrees {X : SSet.{u + 1}}
    (hX : ∀ n : ℕ, HasCardinalLT (X _⦋n⦌) Cardinal.univ.{u, u + 1}) :
    IsKappaSmall X Cardinal.univ.{u, u + 1} := by
  have : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩
  have hℕ : HasCardinalLT ℕ Cardinal.univ.{u, u + 1} := by
    simp [HasCardinalLT]
  refine (hasCardinalLT_sigma _ _ hℕ hX).of_injective (fun x : X.N ↦ ⟨x.dim, x.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : X.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

/-- A simplicial set of the universe `u + 1` has fewer than `Cardinal.univ.{u, u + 1}`
nondegenerate simplices if and only if it is degreewise `u`-small. -/
theorem isKappaSmall_univ_iff (X : SSet.{u + 1}) :
    IsKappaSmall X Cardinal.univ.{u, u + 1} ↔ FunctorToTypes.Small.{u} X := by
  constructor
  · intro hX
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n => exact (hasCardinalLT_univ_iff_small _).1 (hasCardinalLT_simplices_univ hX n)
  · intro hX
    exact isKappaSmall_univ_of_degrees fun n ↦ (hasCardinalLT_univ_iff_small _).2 (hX (op ⦋n⦌))

set_option backward.isDefEq.respectTransparency false in
/-- A space of `spaces.{u + 1}` is essentially `Cardinal.univ.{u, u + 1}`-small if and only if it
is essentially `u`-small. -/
theorem isEssentiallyCardinalSmallSpace_univ_iff (x : spaces.{u + 1} _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace Cardinal.univ.{u, u + 1} x ↔
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv x).obj := by
  let Z := (spaces.vertexEquiv x).obj
  let : Z.KanComplex := (spaces.vertexEquiv x).property
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    let : A.obj.KanComplex := A.property
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.obj).KanComplex := kanComplex_ulift A.obj
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).KanComplex := kanComplex_ulift Z
    obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization
      toKanHomotopyCategory.{u + 2} e.hom
    have hfIso : IsIso (toKanHomotopyCategory.{u + 2}.map f) := by rw [hf]; infer_instance
    have hfGeom : simplicialGeometricWeakEquivalences f :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hfIso
    let g : A.obj ⟶ Z :=
      { app d := TypeCat.ofHom fun a ↦ (f.app d (ULift.up.{u + 2, u + 1} a)).down
        naturality d₁ d₂ φ := by
          apply ConcreteCategory.hom_ext
          intro a
          exact congrArg ULift.down
            (congrArg (fun k : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.obj).obj d₁ ⟶
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).obj d₂ ↦
              k (ULift.up.{u + 2, u + 1} a)) (f.naturality φ)) }
    have hg : (SSet.uliftFunctor.{u + 2, u + 1}).map g = f := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a⟩
      rfl
    have hgGeom : simplicialGeometricWeakEquivalences g := by
      rw [← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} g, hg]
      exact hfGeom
    exact ⟨A.obj, (isKappaSmall_univ_iff A.obj).1 hA, A.property, g, hgGeom⟩
  · rintro ⟨K, hK, hKan, g, hg⟩
    let : K.KanComplex := hKan
    have hLift : simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{u + 2, u + 1}).map g) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} g).2 hg
    have hLiftIso : IsIso (toKanHomotopyCategory.{u + 2}.map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map g)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hLift
    exact ⟨⟨K, hKan⟩, (isKappaSmall_univ_iff K).2 hK,
      ⟨asIso (toKanHomotopyCategory.{u + 2}.map ((SSet.uliftFunctor.{u + 2, u + 1}).map g))⟩⟩

/-- The connected components of a space of `spaces.{u + 1}` are essentially
`Cardinal.univ.{u, u + 1}`-small if and only if they are essentially `u`-small. -/
theorem hasEssentiallyCardinalSmallComponents_univ_iff (x : spaces.{u + 1} _⦋0⦌) :
    HasEssentiallyCardinalSmallComponents Cardinal.univ.{u, u + 1} x ↔
      ∀ c, IsEssentiallySmallSpace.{u} (kanComponent (spaces.vertexEquiv x) c).obj := by
  refine forall_congr' fun c ↦ ?_
  rw [isEssentiallyCardinalSmallSpace_univ_iff, spaces.vertexEquiv_ofKan]

/-- A morphism of `spaces.{u + 1}` has essentially `Cardinal.univ.{u, u + 1}`-small homotopy
fibers if and only if its homotopy fibers are essentially `u`-small. -/
theorem hasEssentiallyCardinalSmallFibers_univ_iff {x y : spaces.{u + 1} _⦋0⦌} (e : Edge x y) :
    HasEssentiallyCardinalSmallFibers Cardinal.univ.{u, u + 1} e ↔
      ∀ (R : KanFibrationReplacement (spacesHom e).hom) (b : (spaces.vertexEquiv y).obj _⦋0⦌),
        IsEssentiallySmallSpace.{u} (replacementFiber R b).obj := by
  refine forall_congr' fun R ↦ forall_congr' fun b ↦ ?_
  rw [isEssentiallyCardinalSmallSpace_univ_iff, spaces.vertexEquiv_ofKan]

/-- **HTT Lemma 6.3.5.27 for essentially small spaces**, as used at the end of the proof of HTT
Lemma 6.3.5.15. Let `q` be a colimit cone on a simplicial object `X` of `Ŝ = spaces.{u + 1}`.
Suppose that

* every connected component of every `Xₙ` is essentially `u`-small, and
* for every `φ : [m] → [n]`, the homotopy fibers of `Xₙ → Xₘ` are essentially `u`-small.

Then the homotopy fibers of the map from `Xₙ` to the geometric realization are essentially
`u`-small, for every `n`; for `n = 0` this is the map `X₀ → |X|`. -/
theorem hasEssentiallySmallFibers_geometricRealization
    (q : simplicialRightCone (simplexCategoryNerve.{u + 2}).op ⟶ spaces.{u + 1})
    (hq : IsColimitDiagram q)
    (ha : ∀ n c, IsEssentiallySmallSpace.{u}
      (kanComponent (spaces.vertexEquiv
        ((colimitConeDiagram q).app (op ⦋0⦌) (CechTruncation.degreeVertex n))) c).obj)
    (hb : ∀ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
      (R : KanFibrationReplacement (spacesHom ((CechTruncation.degreeEdge φ).map (colimitConeDiagram q))).hom)
      b, IsEssentiallySmallSpace.{u} (replacementFiber R b).obj) (n : ℕ)
    (R : KanFibrationReplacement
      (spacesHom (colimitConeLeg q (CechTruncation.degreeVertex n))).hom) (b) :
    IsEssentiallySmallSpace.{u} (replacementFiber R b).obj := by
  have : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩
  refine (hasEssentiallyCardinalSmallFibers_univ_iff _).1
    (hasEssentiallyCardinalSmallFibers_geometricRealization Cardinal.aleph0_lt_univ q hq
      (fun n ↦ (hasEssentiallyCardinalSmallComponents_univ_iff _).2 (ha n))
      (fun φ ↦ (hasEssentiallyCardinalSmallFibers_univ_iff _).2 (hb φ)) n) R b

end

end HigherToposTheory
