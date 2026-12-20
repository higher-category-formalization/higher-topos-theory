module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Cofinality of a small undercategory projection

[HTT Definition 5.4.5.8 and Example 5.4.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=457)
(April 2017, printed p. 439). Weak cofinality asks for an edge from each target vertex to
the image of some source vertex. For κ-cofinality we apply this test to the induced
functors on undercategories of all κ-small, weakly contractible diagrams.

For the projection from the undercategory of `p : K ⟶ C`, a test diagram
`t : T ⟶ C_{p/}` classifies a diagram `q : K ⋆ T ⟶ C`. Join associativity
identifies the iterated undercategory with `C_{q/}`, and identifies the induced
functor with restriction along the actual right inclusion `T ⟶ K ⋆ T`.
HTT Lemma 4.2.3.6 makes this inclusion right anodyne, so the restriction is
a trivial Kan fibration. The same holds for the induced functor.

The predicates express the cofinality conditions on simplicial maps. In the
source these maps are functors between filtered ∞-categories. In the example
the source is itself κ-filtered by HTT Lemma 5.3.1.21. The cardinal universe
is independent of the common simplicial universe of the diagrams and categories.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

/-- HTT Definition 5.4.5.8, first condition. Each target vertex admits an edge
to the image of a source vertex. -/
@[expose] def IsWeaklyCofinal {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty (SSet.Edge y (f.app (op ⦋0⦌) x))

/-- HTT Definition 5.4.5.8, second condition. The actual induced functor on
undercategories is weakly cofinal for every κ-small weakly contractible test shape. -/
@[expose] def IsKappaCofinal {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃T : SSet.{u}⦄, HasCardinalLT T.N κ → IsWeaklyContractible T →
    ∀ t : T ⟶ C, IsWeaklyCofinal (simplicialUndercategoryPostcomp t f)

noncomputable section

/-- A trivial Kan fibration is surjective on vertices, so identity edges
witness weak cofinality. -/
theorem isWeaklyCofinal_of_trivialKanFibrations {C D : SSet.{u}} {f : C ⟶ D}
    (hf : trivialKanFibrations f) : IsWeaklyCofinal f := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hf
  intro y
  refine ⟨s.app (op ⦋0⦌) y, ⟨(SSet.Edge.id y).ofEq rfl ?_⟩⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) y).symm

/-- By HTT Lemma 4.2.3.6 with empty left source, the actual right inclusion
is right anodyne when the right factor is weakly contractible. -/
theorem isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible {K T : SSet.{u}}
    (hT : IsWeaklyContractible T) : IsRightAnodyne (simplicialJoinInr K T) := by
  let i := initial.to K
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) T
  have he : e.hom ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) = simplicialJoinInr K T :=
    (simplicialJoinInr_naturality i (𝟙 T)).trans (Category.id_comp _)
  rw [← he]
  intro X Y f hf
  let : HasLiftingProperty (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)) f :=
    isRightAnodyne_simplicialJoin_map_of_weaklyContractible i hT f hf
  infer_instance

/-- Restriction on the original undercategories along the canonical right inclusion.
The equality allows the restricted diagram to be specified by its original map. -/
abbrev simplicialUndercategoryJoinRightRestrict {K T C : SSet.{u}}
    (q : simplicialJoin K T ⟶ C) {r : T ⟶ C} (hr : simplicialJoinInr K T ≫ q = r) :
    simplicialUndercategory q ⟶ simplicialUndercategory r :=
  simplicialUndercategoryChange q (simplicialJoinInr K T) (𝟙 C) (by simpa only [Category.comp_id])

/-- The actual right restriction in HTT Example 5.4.5.9 is a trivial Kan fibration
for any diagram on the join with weakly contractible right factor. -/
theorem trivialKanFibrations_simplicialUndercategoryJoinRightRestrict
    {K T C : SSet.{u}} [C.Quasicategory] (q : simplicialJoin K T ⟶ C) {r : T ⟶ C}
    (hr : simplicialJoinInr K T ≫ q = r) (hT : IsWeaklyContractible T) :
    trivialKanFibrations (simplicialUndercategoryJoinRightRestrict q hr) := by
  subst r
  exact trivialKanFibrations_simplicialUndercategoryRestrict _
    (isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible hT) q

/-- The right restriction of the joined diagram is the projected test diagram. -/
theorem simplicialJoinInr_comp_undercategoryTranspose {K T C : SSet.{u}}
    {p : K ⟶ C} (t : T ⟶ simplicialUndercategory p) :
    simplicialJoinInr K T ≫ (simplicialUndercategoryHomEquiv p T t).val =
      t ≫ simplicialUndercategoryProjection p :=
  (simplicialUndercategoryProjection_homEquiv p t).symm

/-- Under the iterated undercategory isomorphism, the induced functor for
the original projection is exactly right restriction. Both shapes are arbitrary. -/
theorem simplicialUndercategoryIteratedIso_hom_comp_joinRightRestrict {K T C : SSet.{u}}
    {p : K ⟶ C} (t : T ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryIteratedIso t).hom ≫
      simplicialUndercategoryJoinRightRestrict (simplicialUndercategoryHomEquiv p T t).val
        (simplicialJoinInr_comp_undercategoryTranspose t) =
      simplicialUndercategoryPostcomp t (simplicialUndercategoryProjection p) := by
  let Z := simplicialUndercategory t
  let π := simplicialUndercategoryProjection p
  let q := (simplicialUndercategoryHomEquiv p T t).val
  apply (simplicialUndercategoryHomEquiv (t ≫ π) Z).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_postcomp t π (𝟙 Z)
  rw [Category.id_comp] at h
  rw [h, simplicialUndercategoryProjection_homEquiv p
    (simplicialUndercategoryHomEquiv t Z (𝟙 Z)).val]
  have hchange := simplicialUndercategoryHomEquiv_change q (simplicialJoinInr K T) (𝟙 C)
    (r := t ≫ π) (by simpa only [Category.comp_id] using
      simplicialJoinInr_comp_undercategoryTranspose t) (simplicialUndercategoryIteratedIso t).hom
  have hassoc := simplicialUndercategoryHomEquiv_comp_iteratedIso_hom t (𝟙 Z)
  rw [Category.id_comp] at hassoc
  rw [hchange, Category.comp_id, hassoc]
  have hinr : simplicialJoinBifunctor.map (simplicialJoinInr K T ×ₘ 𝟙 Z) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator K T Z).hom =
        simplicialJoinInr K (simplicialJoin T Z) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K T Z
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ _) hinr)

/-- The induced functor on the original undercategories is a trivial Kan
fibration for every weakly contractible test shape. -/
theorem trivialKanFibrations_simplicialUndercategoryPostcomp_projection
    {K T C : SSet.{u}} [C.Quasicategory] {p : K ⟶ C}
    (t : T ⟶ simplicialUndercategory p) (hT : IsWeaklyContractible T) :
    trivialKanFibrations (simplicialUndercategoryPostcomp t (simplicialUndercategoryProjection p)) := by
  rw [← simplicialUndercategoryIteratedIso_hom_comp_joinRightRestrict t]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations_simplicialUndercategoryJoinRightRestrict _
      (simplicialJoinInr_comp_undercategoryTranspose t) hT)

/-- HTT Example 5.4.5.9. The projection from the undercategory of a κ-small
diagram in a κ-filtered ∞-category is κ-cofinal, and its source is κ-filtered. -/
theorem IsKappaFiltered.undercategoryProjection_kappaCofinal
    {K C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ)
    (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    IsKappaFiltered (HigherToposTheory.simplicialUndercategory p) κ ∧
      IsKappaCofinal (simplicialUndercategoryProjection p) κ := by
  let : C.Quasicategory := hC.1
  exact ⟨hC.simplicialUndercategory hK p, fun _ _ hT t ↦
    isWeaklyCofinal_of_trivialKanFibrations
      (trivialKanFibrations_simplicialUndercategoryPostcomp_projection t hT)⟩

/-- In the walking composable pair, take the undercategory of the first edge.
The test diagram classified by the simplex `0, 1, 1, 2` projects to the second
edge. Its induced functor is weakly cofinal and admits a section. -/
theorem kappaCofinalUndercategoryProjection_composablePair :
    let C : SSet.{u} := Δ[2]
    let p : (Δ[1] : SSet.{u}) ⟶ C := stdSimplex.δ (2 : Fin 3)
    IsKappaCofinal (simplicialUndercategoryProjection p) Cardinal.aleph0.{v} ∧
      ∃ t : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p,
        t ≫ simplicialUndercategoryProjection p = stdSimplex.δ (0 : Fin 3) ∧
        IsWeaklyCofinal (simplicialUndercategoryPostcomp t (simplicialUndercategoryProjection p)) ∧
        ∃ s, s ≫ simplicialUndercategoryPostcomp t (simplicialUndercategoryProjection p) = 𝟙 _ := by
  dsimp only
  let C : SSet.{u} := Δ[2]
  let T : SSet.{u} := Δ[1]
  let p : T ⟶ C := stdSimplex.δ (2 : Fin 3)
  let q : simplicialJoin T T ⟶ C :=
    (simplicialJoinStdIso 1 1).hom ≫ stdSimplex.σ (1 : Fin 3)
  have hl : simplicialJoinInl T T ≫ q = p := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinStdIso_inl]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
    decide
  have hr : simplicialJoinInr T T ≫ q = stdSimplex.δ (0 : Fin 3) := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
    decide
  let t := (simplicialUndercategoryHomEquiv p T).symm ⟨q, hl⟩
  have ht : t ≫ simplicialUndercategoryProjection p = stdSimplex.δ (0 : Fin 3) := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [t]
    rw [Equiv.apply_symm_apply]
    exact hr
  have hC : IsKappaFiltered C Cardinal.aleph0.{v} :=
    (isKappaFiltered_iff_of_iso (stdSimplex.isoNerve.{u} 2) _).2
      ((isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
        fun _ _ ↦ ⟨ULift.up (Fin.last 2), fun a _ ↦ Fin.le_last a.down⟩)
  have hT : IsKappaFiltered T Cardinal.aleph0.{v} :=
    (isKappaFiltered_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  have hsmall : HasCardinalLT T.N Cardinal.aleph0.{v} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance
  let : C.Quasicategory := hC.1
  have h := (hC.undercategoryProjection_kappaCofinal hsmall p).2
  exact ⟨h, t, ht, h hsmall hT.isWeaklyContractible t,
    exists_section_of_trivialKanFibrations
      (trivialKanFibrations_simplicialUndercategoryPostcomp_projection t hT.isWeaklyContractible)⟩

end

end HigherToposTheory
