/-
The private `exists_isRightAnodyne_section` and the treatment of the trivial Kan fibration factor
in `hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict_of_trivialKanFibrations`
and `categoricalEquivalences_simplicialUndercategoryRestrict_of_trivialKanFibrations` follow the
private `colimitOfTrivial`, and the factorization in
`IsCofinal.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict` and
`IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict` follows the proof of
`IsRightCofinal.isColimitCocone_iff`, both in
LeanFormalizations/Quasicategories/CofinalRestriction.lean. The two-out-of-three arguments in the
Kan homotopy category follow the private `inverse_comp_iff` in
LeanFormalizations/Quasicategories/Cofinality.lean. Both files are at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter2.UndercategoryFibers
public import HigherToposTheory.Chapter2.InfinityColimits
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Cofinal maps and undercategories

HTT Proposition 4.1.1.7 and the forward implications of Proposition 4.1.1.8
(April 9, 2017, printed p. 226,
[PDF p. 244](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=244)).

Fix a cofinal map `v : K' ⟶ K` and a diagram `p : K ⟶ C` in a quasicategory.
Restricting join extensions along `v` is a map of Book undercategories
`C_{p/} ⟶ C_{pv/}` over `C`. We show three things about it.

* Over each vertex `x` of `C` it restricts to a simplicial homotopy
  equivalence of the strict fibers, which are Kan complexes
  (Proposition 4.1.1.7).
* It passes the shared categorical-equivalence test
  `SSet.categoricalEquivalences` (the implication from (1) to (2) in
  Proposition 4.1.1.8). The leaf module
  `HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence` deduces that it
  is a categorical equivalence in the sense of Definition 1.1.5.14.
* A vertex of `C_{p/}` is strongly initial exactly when its image in
  `C_{pv/}` is (the implication from (1) to (3), together with its converse
  for a fixed cocone).

## The route

The source compares the fiber of `C_{p/}` over `x` with the sections of the
right fibration `C_{/x} ⟶ C` over `K`. It relates the two Kan complexes only
through the chain of weak equivalences of Lemma 4.1.1.5 and Remark 4.1.1.6,
which passes through the straightening of a two-object ∞-category. The source
then obtains (2) from Proposition 4.1.1.7 and Corollary 2.4.4.4. We use
neither. Instead we factor `v` as a right
anodyne map `i : K' ⟶ Y` followed by a trivial Kan fibration `g : Y ⟶ K`
(Corollary 4.1.1.12). Restricting along `i` is a trivial Kan fibration, both
of undercategories and of their strict fibers (Proposition 2.1.2.5). The
trivial Kan fibration `g` has a section `s`, and `s` is right anodyne. So
restricting along `s` is again a trivial Kan fibration, and it undoes
restricting along `g` because `s ≫ g` is the identity. A two-out-of-three
argument, in the Kan homotopy category for fibers and in the shared test for
undercategories, shows that restricting along `g` is an equivalence.

This route is adapted from the shared
`LeanFormalizations.Quasicategories.CofinalRestriction` (see the notice at the
top of this file). The treatment of `g` follows its private
`colimitOfTrivial`, and the factorization follows its proof of
`IsRightCofinal.isColimitCocone_iff`, which we reuse for (1) ⇒ (3). The
two-out-of-three arguments in the Kan homotopy category follow the private
`inverse_comp_iff` of the shared `Cofinality`.

Only the forward half of Corollary 4.1.1.12 is used, which produces the
factorization from cofinality. Neither the source nor the Book uses
Proposition 4.1.1.8 to prove that half, so the argument is not circular.

## Colimits

A colimit of `p` in the sense of Definition 1.2.13.4 is an initial vertex of
`C_{p/}`. A vertex of `C_{p/}` is a map `K ⋆ Δ⁰ ⟶ C` extending `p`, and its
image in `C_{pv/}` is its composite with `v ⋆ Δ⁰`. Here initial means
strongly initial, the shared `LeanFormalizations.Quasicategories.IsInitial`,
which is dual to Definition 1.2.12.3. The printed notion is the dual of
Definition 1.2.12.1 (Remark 1.2.12.6). In a quasicategory the two agree by
the dual of Corollary 1.2.12.5 (in Remark 1.2.12.6,
`SimplicialMap.isHInitial_iff_isInitial`). The leaf module
`HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence` uses it to restate
(1) ⇒ (3) for initial objects in the printed sense
(`IsCofinal.isHInitial_simplicialUndercategoryRestrict_iff`).

## What is missing

* The comparison of `SSet.categoricalEquivalences` with Definition 1.1.5.14
  is proved in one direction only: every map in the shared test is a
  categorical equivalence in the printed sense
  (`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`, in
  `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`). It
  carries assertion (2) from the shared test to Definition 1.1.5.14 in
  `HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence`, which this
  file does not import. The converse, from Definition 1.1.5.14 to the shared
  test, is open.
* The converse implications test cofinality on the ∞-category of spaces.
  Lemma 4.1.1.5 is available in `JoinParameterComparison`. The classification
  of right fibrations (Corollary 3.3.2.8) and limits of spaces (Corollary 4.2.4.8)
  remain open. The ∞-category of spaces is large, so the converses also need `C`
  in a universe above that of `K` and `K'`, which the statements here exclude.
* The specific chain of Remark 4.1.1.6 remains open.

All simplicial sets lie in one universe `u`, as in `HigherToposTheory.IsCofinal`.
In particular the ambient quasicategory lies in the same universe as the
diagram shapes.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  IsInitial joinExtensionsRestrict joinExtensionsRestrictTo
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms rightAnodyneExtensions_of_section)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Restriction along the two factors -/

/-- A trivial Kan fibration has a right anodyne section. -/
private theorem exists_isRightAnodyne_section {Y K : SSet.{u}} {g : Y ⟶ K}
    (hg : trivialKanFibrations g) : ∃ s : K ⟶ Y, s ≫ g = 𝟙 K ∧ IsRightAnodyne s := by
  have hg' : (monomorphisms SSet.{u}).rlp g := by
    rw [SSet.rlp_monomorphisms]
    exact hg
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hg'
  exact ⟨s, hs, (isRightAnodyne_iff_rightAnodyneExtensions s).2
    (rightAnodyneExtensions_of_section hg' s hs)⟩

/-- Restricting strict fibers along a right anodyne map, with a prescribed
identification of the restricted diagram, is a homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_fiberRestrictTo {A B C : SSet.{u}}
    [C.Quasicategory] {P : B ⟶ C} {R : A ⟶ C} (j : A ⟶ B) (hj : IsRightAnodyne j)
    (e : j ≫ P = R) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrictTo P j e x) := by
  subst R
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_simplicialUndercategoryFiberRestrict P j hj x

/-- Restricting undercategories along a right anodyne map, with a prescribed
identification of the restricted diagram, passes the categorical-equivalence test. -/
private theorem categoricalEquivalences_restrictTo {A B C : SSet.{u}}
    [C.Quasicategory] {P : B ⟶ C} {R : A ⟶ C} (j : A ⟶ B) (hj : IsRightAnodyne j)
    (e : j ≫ P = R) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := R) P j (𝟙 C) (by rw [Category.comp_id, e])) := by
  subst R
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_simplicialUndercategoryRestrict j hj P

/-- The strict fibers of an undercategory as an object of the Kan homotopy category. -/
private abbrev fiberObject {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : KanHomotopyCategory.{u} :=
  ⟨simplicialUndercategoryFiber p x, kanComplex_simplicialUndercategoryFiber p x⟩

/-- Let `g : Y ⟶ K` be a trivial Kan fibration and `p : K ⟶ C` a diagram in a
quasicategory. Over every vertex `x` of `C`, restriction along `g` gives a
simplicial homotopy equivalence from the strict fiber of `C_{p/}` to that of
`C_{pg/}`. Restriction along a right anodyne section of `g` is a left inverse
and is a trivial Kan fibration on fibers. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict_of_trivialKanFibrations
    {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p g x) := by
  obtain ⟨s, hs, hsa⟩ := exists_isRightAnodyne_section hg
  have e : s ≫ g ≫ p = p := by rw [← Category.assoc, hs, Category.id_comp]
  let a := simplicialUndercategoryFiberRestrict p g x
  let b := simplicialUndercategoryFiberRestrictTo (g ≫ p) s e x
  have hab : a ≫ b = 𝟙 _ := by
    dsimp only [a, b, simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberRestrictTo]
    rw [simplicialUndercategoryFiberChange_comp]
    simp only [hs, Category.id_comp]
    apply pullback.hom_ext <;>
      simp only [simplicialUndercategoryFiberChange_fst, simplicialUndercategoryFiberChange_snd,
        simplicialUndercategoryChange_id, Category.id_comp, Category.comp_id]
  let X := fiberObject p x
  let Z := fiberObject (g ≫ p) x
  have : IsIso (KanHomotopyCategory.classOf (X := Z) (Y := X) b) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_fiberRestrictTo s hsa e x)
  have h : KanHomotopyCategory.classOf (X := X) (Y := Z) a ≫
      KanHomotopyCategory.classOf (X := Z) (Y := X) b = 𝟙 X := by
    rw [← KanHomotopyCategory.classOf_comp, hab]
    rfl
  have : IsIso (KanHomotopyCategory.classOf (X := X) (Y := Z) a) := by
    rw [IsIso.eq_inv_of_inv_hom_id h]
    infer_instance
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 this

/-- Let `g : Y ⟶ K` be a trivial Kan fibration and `p : K ⟶ C` a diagram in a
quasicategory. Restriction `C_{p/} ⟶ C_{pg/}` of Book undercategories along `g`
passes the shared categorical-equivalence test `SSet.categoricalEquivalences`.
Restriction along a right anodyne section of `g` is a left inverse and is a
trivial Kan fibration. -/
theorem categoricalEquivalences_simplicialUndercategoryRestrict_of_trivialKanFibrations
    {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := g ≫ p) p g (𝟙 C) (by simp)) := by
  obtain ⟨s, hs, hsa⟩ := exists_isRightAnodyne_section hg
  have e : s ≫ g ≫ p = p := by rw [← Category.assoc, hs, Category.id_comp]
  let b := simplicialUndercategoryChange (r := p) (g ≫ p) s (𝟙 C) (by rw [Category.comp_id, e])
  have hab : simplicialUndercategoryChange (r := g ≫ p) p g (𝟙 C) (by simp) ≫ b = 𝟙 _ := by
    dsimp only [b]
    rw [simplicialUndercategoryChange_comp]
    simp only [hs, Category.id_comp]
    exact simplicialUndercategoryChange_id p
  refine SSet.categoricalEquivalences.of_postcomp _ b
    (categoricalEquivalences_restrictTo s hsa e) ?_
  rw [hab]
  exact SSet.categoricalEquivalences.id_mem _

/-! ### Proposition 4.1.1.7 -/

/-- **HTT Proposition 4.1.1.7.** Let `v : K' ⟶ K` be cofinal and `p : K ⟶ C` a
diagram in a quasicategory. Over every vertex `x` of `C`, restriction along `v`
gives a simplicial homotopy equivalence from the strict fiber of `C_{p/}` to
that of `C_{pv/}`. Both fibers are Kan complexes by
`kanComplex_simplicialUndercategoryFiber`. -/
theorem IsCofinal.hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict
    {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p v x) := by
  obtain ⟨Y, i, g, hi, hg, rfl⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations v).1 hv
  let a := simplicialUndercategoryFiberRestrict p g x
  let b := simplicialUndercategoryFiberRestrictTo (g ≫ p) i (Category.assoc i g p).symm x
  have hab : a ≫ b = simplicialUndercategoryFiberRestrict p (i ≫ g) x := by
    dsimp only [a, b, simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberRestrictTo]
    rw [simplicialUndercategoryFiberChange_comp]
    simp only [Category.id_comp]
  rw [← hab]
  let X := fiberObject p x
  let Z := fiberObject (g ≫ p) x
  let W := fiberObject ((i ≫ g) ≫ p) x
  have : IsIso (KanHomotopyCategory.classOf (X := X) (Y := Z) a) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict_of_trivialKanFibrations
        hg p x)
  have : IsIso (KanHomotopyCategory.classOf (X := Z) (Y := W) b) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_fiberRestrictTo i hi (Category.assoc i g p).symm x)
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := W),
    KanHomotopyCategory.classOf_comp (Y := Z)]
  infer_instance

/-! ### Proposition 4.1.1.8, forward implications -/

/-- **HTT Proposition 4.1.1.8, (1) ⇒ (2)**, in the shared categorical-equivalence
test. If `v : K' ⟶ K` is cofinal, then for every diagram `p : K ⟶ C` in a
quasicategory, restriction `C_{p/} ⟶ C_{pv/}` of Book undercategories passes
`SSet.categoricalEquivalences`. The form for Definition 1.1.5.14 is
`IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict` in
`HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence`. -/
theorem IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict
    {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) := by
  obtain ⟨Y, i, g, hi, hg, rfl⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations v).1 hv
  have h : simplicialUndercategoryChange (r := g ≫ p) p g (𝟙 C) (by simp) ≫
      simplicialUndercategoryChange (r := (i ≫ g) ≫ p) (g ≫ p) i (𝟙 C) (by simp) =
      simplicialUndercategoryChange (r := (i ≫ g) ≫ p) p (i ≫ g) (𝟙 C) (by simp) := by
    rw [simplicialUndercategoryChange_comp]
    simp only [Category.id_comp]
  rw [← h]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_simplicialUndercategoryRestrict_of_trivialKanFibrations hg p)
    (categoricalEquivalences_restrictTo i hi (Category.assoc i g p).symm)

/-- Same-ambient restriction of Book undercategories is the shared restriction
of join extensions. -/
private theorem simplicialUndercategoryChange_app_eq_joinExtensionsRestrict
    {K' K C : SSet.{u}} (v : K' ⟶ K) (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)).app _ c =
      (joinExtensionsRestrict v p).app _ c := by
  have h := simplicialUndercategoryIsoShared_restrict p v rfl
  simp only [joinExtensionsRestrictTo, eqToHom_refl] at h
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) c) h

/-- **HTT Proposition 4.1.1.8, (1) ⇒ (3).** Let `v : K' ⟶ K` be cofinal and
`p : K ⟶ C` a diagram in a quasicategory. A vertex `c` of `C_{p/}`, that is, a
cocone `K ⋆ Δ⁰ ⟶ C` on `p`, is strongly initial exactly when its restriction
along `v`, a vertex of `C_{pv/}`, is strongly initial. So `v` carries colimit
cocones of `p` to colimit cocones of `pv`, and conversely. This is the shared
`LeanFormalizations.Quasicategories.IsRightCofinal.isColimitCocone_iff` for the
Book undercategories. -/
theorem IsCofinal.isInitial_simplicialUndercategoryRestrict_iff
    {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInitial (simplicialUndercategory p) c ↔
      IsInitial (simplicialUndercategory (v ≫ p))
        ((simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)).app _ c) := by
  rw [simplicialUndercategoryChange_app_eq_joinExtensionsRestrict]
  exact ((isCofinal_iff_isRightCofinal v).1 hv).isColimitCocone_iff p c

/-- Cofinal restriction preserves and reflects the colimit property of the
specified cone, using the actual map on joins. -/
theorem isColimitDiagram_restrict_iff {L K C : SSet.{u}} [C.Quasicategory]
    {v : L ⟶ K} (hv : IsCofinal v) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let r := simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)
  have h := hv.isInitial_simplicialUndercategoryRestrict_iff p x
  change IsInfinityColimit p x ↔ IsInfinityColimit (v ≫ p) (r.app (op ⦋0⦌) x) at h
  let c' := simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hbase : simplicialJoinInl L Δ[0] ≫ c' = v ≫ p := by
    simp only [c', p, ← Category.assoc, simplicialJoinInl_naturality]
  have e : (simplicialUndercategoryVertexEquiv (v ≫ p) (r.app (op ⦋0⦌) x)) =
      ⟨c', hbase⟩ := by
    apply (simplicialUndercategoryVertexEquiv (v ≫ p)).symm.injective
    rw [Equiv.symm_apply_apply]
    dsimp only [x]
    simp only [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp]
    congr 1
    apply (simplicialUndercategoryHomEquiv (v ≫ p) Δ[0]).injective
    apply Subtype.ext
    dsimp only [r]
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.comp_id]
  have h' := isInfinityColimit_iff_isColimitDiagram (v ≫ p) (r.app (op ⦋0⦌) x)
  rw [e] at h'
  exact h.trans h'

end

end HigherToposTheory
