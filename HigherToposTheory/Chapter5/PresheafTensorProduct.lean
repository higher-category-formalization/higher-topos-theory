module

public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-!
# The universal tensor product of presheaf ∞-categories

[HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487) (April 9, 2017,
printed p. 469, PDF p. 487) identifies colimit-preserving functors `C' → Fun^L(C, D)` with
bifunctors `C × C' → D` preserving colimits separately in each variable, and asserts that such
bifunctors admit a universal recipient `C ⊗ C'`. The internal-hom clause is
`ColimitPreservingBifunctors.funLCurryingIso`. Here we prove the tensor clause for presheaf
∞-categories, the case from which a general presentable `C ⊗ C'` is obtained by localization.

For small simplicial sets `A, B` and any quasicategory `D` admitting `u`-small colimits:

* `PresheafTensorProduct.categoricalEquivalences_bifunctorRestriction`: restriction along the
  product of the two actual printed Yoneda maps,
  `Fun^{L,L}(P(A) × P(B), D) ⟶ Fun(A × B, D)`, is a categorical equivalence. This is the
  bivariant form of HTT Theorem 5.1.5.6.

The proof combines `funLCurryingIso`, HTT Theorem 5.1.5.6 for `P(B)` with the cocomplete target
`Fun^L(P(A), D)`, postcomposition with HTT Theorem 5.1.5.6 for `P(A)`, and the closed
self-enrichment isomorphism `Fun(B, Fun(A, D)) ≅ Fun(A × B, D)`, which we identify with the
literal restriction map using `selfEnrichmentTensorIso_pre`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ColimitPreservingBifunctors
open scoped Simplicial

universe u w v

namespace HigherToposTheory

section SelfEnrichment

variable {V : Type*} [Category V] [MonoidalCategory V] [MonoidalClosed V]

/-- Naturality of the closed self-enrichment tensor comparison `ihom (x ⊗ a) ≅ ihom x ⋙ ihom a`
in both tensor factors: precomposition along `f ⊗ g` corresponds to precomposition along `f`
inside and along `g` outside. -/
theorem selfEnrichmentTensorIso_pre {x x' a a' : V} (f : x' ⟶ x) (g : a' ⟶ a) (y : V) :
    (selfEnrichmentTensorIso x a).hom.app y ≫ (ihom a).map ((pre f).app y) ≫
        (pre g).app ((ihom x').obj y) =
      (pre (f ⊗ₘ g)).app y ≫ (selfEnrichmentTensorIso x' a').hom.app y := by
  apply uncurry_injective
  apply uncurry_injective
  rw [selfEnrichmentTensorIso_uncurry, uncurry_pre]
  have h := selfEnrichmentTensorIso_uncurry (x := x) (a := a)
    (𝟙 ((ihom (x ⊗ a)).obj y))
  rw [Category.id_comp, uncurry_id_eq_ev] at h
  conv_lhs =>
    rw [← Category.assoc, uncurry_pre_app, uncurry_natural_right, ← Category.assoc,
      uncurry_pre_app, uncurry_natural_left]
  rw [h]
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc]

/-- The inverse form of `selfEnrichmentTensorIso_pre`. -/
theorem selfEnrichmentTensorIso_pre_inv {x x' a a' : V} (f : x' ⟶ x) (g : a' ⟶ a) (y : V) :
    (selfEnrichmentTensorIso x a).hom.app y ≫ (ihom a).map ((pre f).app y) ≫
        (pre g).app ((ihom x').obj y) ≫ (selfEnrichmentTensorIso x' a').inv.app y =
      (pre (f ⊗ₘ g)).app y := by
  rw [← Category.assoc ((ihom a).map _), ← Category.assoc,
    selfEnrichmentTensorIso_pre, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end SelfEnrichment

namespace PresheafTensorProduct

noncomputable section

/-- The original small simplicial set `A`, lifted into the common ambient universe in which the
presheaf ∞-category `P(A)` lives. -/
abbrev source (A : SSet.{u}) : SSet.{max (u + 1) w} :=
  PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)

/-- `Fun^L(P(A), D)` is literally the full subcategory of small-colimit-preserving functors
used in HTT Theorem 5.1.5.6. -/
theorem funL_presheaves_eq (A : SSet.{u}) (D : SSet.{max (u + 1) w}) :
    funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D =
      PresheafAmbient.colimitPreservingFunctors.{u, w} A D := by
  unfold funL functorsPreservingColimits PresheafAmbient.colimitPreservingFunctors
  congr 1

/-- Restriction of a small-colimit-preserving functor `P(A) ⟶ D` along the actual printed Yoneda
map of `A`. -/
def funLYonedaRestriction (A : SSet.{u}) (D : SSet.{max (u + 1) w}) :
    (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D : SSet.{max (u + 1) w}) ⟶
      (ihom (source.{u, w} A)).obj D :=
  (funL.{u, max (u + 1) w} _ D).ι ≫ (pre (PresheafAmbient.yoneda.{u, w} A)).app D

private theorem categoricalEquivalences_subcomplex_congr {X Y : SSet.{v}}
    {S T : X.Subcomplex} (h : S = T) (g : X ⟶ Y) :
    categoricalEquivalences (S.ι ≫ g) ↔ categoricalEquivalences (T.ι ≫ g) := by
  subst h
  rfl

/-- **HTT Theorem 5.1.5.6** in the `Fun^L` notation of HTT Remark 5.5.3.9. -/
theorem categoricalEquivalences_funLYonedaRestriction (A : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (funLYonedaRestriction.{u, w} A D) := by
  have h : categoricalEquivalences
      ((PresheafAmbient.colimitPreservingFunctors.{u, w} A D).ι ≫
        (pre (PresheafAmbient.yoneda.{u, w} A)).app D) :=
    PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, w} A hD
  exact (categoricalEquivalences_subcomplex_congr (funL_presheaves_eq.{u, w} A D) _).2 h

/-- Restriction of a bifunctor `P(A) × P(B) ⟶ D`, preserving small colimits separately in each
variable, along the product of the two actual printed Yoneda maps. -/
def bifunctorRestriction (A B : SSet.{u}) (D : SSet.{max (u + 1) w}) :
    (funLL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A)
        (PresheafAmbient.presheaves.{u, w} B) D : SSet.{max (u + 1) w}) ⟶
      (ihom (source.{u, w} A ⊗ source.{u, w} B)).obj D :=
  (funLL.{u, max (u + 1) w} _ _ D).ι ≫
    (pre (PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B)).app D

/-- On vertices, `bifunctorRestriction` sends a separately colimit-preserving bifunctor `T` to
`T` precomposed with the product of the two printed Yoneda maps. -/
theorem bifunctorRestriction_vertex (A B : SSet.{u}) {D : SSet.{max (u + 1) w}}
    (T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶ D)
    (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T) :
    (bifunctorRestriction.{u, w} A B D).app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv _ D T, (functionSpaceVertexEquiv_mem_funLL T).2 hT⟩ =
      functionSpaceVertexEquiv _ D
        ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫ T) := by
  change ((pre (PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B)).app D).app
    (op ⦋0⦌) (functionSpaceVertexEquiv _ D T) = _
  exact functionSpaceVertexEquiv_pre _ T

/-- The bivariant restriction factors through currying, the two one-variable restrictions and the
closed self-enrichment isomorphism. -/
theorem bifunctorRestriction_eq (A B : SSet.{u}) {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    bifunctorRestriction.{u, w} A B D =
      (funLCurryingIso.{u, max (u + 1) w} (C := PresheafAmbient.presheaves.{u, w} A)
          (C' := PresheafAmbient.presheaves.{u, w} B) hD).inv ≫
        funLYonedaRestriction.{u, w} B
          (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D) ≫
        (ihom (source.{u, w} B)).map (funLYonedaRestriction.{u, w} A D) ≫
        (selfEnrichmentTensorIso (source.{u, w} A) (source.{u, w} B)).inv.app D := by
  unfold funLYonedaRestriction bifunctorRestriction
  rw [Category.assoc, ← (pre (PresheafAmbient.yoneda.{u, w} B)).naturality_assoc,
    Functor.map_comp, Category.assoc, funLCurryingIso_inv_ι_assoc]
  congr 1
  exact (selfEnrichmentTensorIso_pre_inv _ _ D).symm

/-- **Bivariant HTT Theorem 5.1.5.6 (presheaf case of the tensor clause of HTT Remark 5.5.3.9).**
For small simplicial sets `A, B` and a quasicategory `D` admitting `u`-small colimits, restricting
a bifunctor `P(A) × P(B) ⟶ D` that preserves small colimits separately in each variable along the
product of the two printed Yoneda maps is a categorical equivalence
`Fun^{L,L}(P(A) × P(B), D) ⟶ Fun(A × B, D)`. -/
theorem categoricalEquivalences_bifunctorRestriction (A B : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (bifunctorRestriction.{u, w} A B D) := by
  let E : SSet.{max (u + 1) w} :=
    (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D : SSet.{max (u + 1) w})
  have : E.Quasicategory := quasicategory_funL _ D
  have : ((ihom (source.{u, w} A)).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  have hE : PresheafAmbient.AdmitsSmallColimits.{u} E := admitsSmallColimits_funL hD
  rw [bifunctorRestriction_eq.{u, w} A B hD]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  refine categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_funLYonedaRestriction.{u, w} B hE) ?_
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.ihom_map (categoricalEquivalences_funLYonedaRestriction.{u, w} A hD) _)
    (categoricalEquivalences.of_isIso _)

/-! ### The universal separately colimit-preserving bifunctor -/

/-- The lift of a product of small simplicial sets is the product of the lifts. -/
def sourceTensorIso (A B : SSet.{u}) :
    source.{u, w} A ⊗ source.{u, w} B ≅ source.{u, w} (A ⊗ B) := by
  letI : PreservesFiniteProducts
      (SSet.uliftFunctor.{u + 1, u} ⋙ PresheafAmbient.ambientLift.{u, w}) := by
    unfold PresheafAmbient.ambientLift SSet.uliftFunctor
    infer_instance
  exact (CartesianMonoidalCategory.prodComparisonIso
    (SSet.uliftFunctor.{u + 1, u} ⋙ PresheafAmbient.ambientLift.{u, w}) A B).symm

/-- The printed Yoneda map of `A × B`, read on the product of the lifts of `A` and `B`. -/
abbrev tensorYoneda (A B : SSet.{u}) :
    source.{u, w} A ⊗ source.{u, w} B ⟶ PresheafAmbient.presheaves.{u, w} (A ⊗ B) :=
  (sourceTensorIso.{u, w} A B).hom ≫ PresheafAmbient.yoneda.{u, w} (A ⊗ B)

/-- There is a bifunctor `P(A) × P(B) ⟶ P(A × B)` that preserves small colimits separately in
each variable and restricts, along the two printed Yoneda maps, to the printed Yoneda map of
`A × B` up to homotopy. -/
theorem exists_tensorBifunctor (A B : SSet.{u}) :
    ∃ T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
        PresheafAmbient.presheaves.{u, w} (A ⊗ B),
      PreservesSmallColimitsSeparately.{u, max (u + 1) w} T ∧
        AreHomotopic ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫ T)
          (tensorYoneda.{u, w} A B) := by
  let P := PresheafAmbient.presheaves.{u, w} (A ⊗ B)
  let PA := PresheafAmbient.presheaves.{u, w} A
  let PB := PresheafAmbient.presheaves.{u, w} B
  have hP : PresheafAmbient.AdmitsSmallColimits.{u} P := admitsSmallColimits_presheaves (A ⊗ B)
  have hR := categoricalEquivalences_bifunctorRestriction.{u, w} A B hP
  have : (funLL.{u, max (u + 1) w} PA PB P : SSet.{max (u + 1) w}).Quasicategory :=
    quasicategory_funLL _ _ P
  have : ((ihom (source.{u, w} A ⊗ source.{u, w} B)).obj P).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff (bifunctorRestriction.{u, w} A B P)).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hR)).2
  obtain ⟨X, ⟨iso⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk (functionSpaceVertexEquiv _ P (tensorYoneda.{u, w} A B)))
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    refine ⟨(functionSpaceVertexEquiv (PA ⊗ PB) P).symm x.val, ?_, ?_⟩
    · rw [← functionSpaceVertexEquiv_mem_funLL, Equiv.apply_symm_apply]
      exact x.property
    · have hx : (bifunctorRestriction.{u, w} A B P).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv _ P
            ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫
              (functionSpaceVertexEquiv (PA ⊗ PB) P).symm x.val) := by
        have h := functionSpaceVertexEquiv_pre
          (PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B)
          ((functionSpaceVertexEquiv (PA ⊗ PB) P).symm x.val)
        rw [Equiv.apply_symm_apply] at h
        exact h
      rw [areHomotopic_iff_functionSpaceIsoClass_eq]
      apply Quotient.sound
      change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ P
          ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫
            (functionSpaceVertexEquiv (PA ⊗ PB) P).symm x.val)) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ P (tensorYoneda.{u, w} A B)))
      rw [← hx]
      exact ⟨iso⟩

set_option backward.isDefEq.respectTransparency false in
/-- A small-colimit-preserving functor after a separately small-colimit-preserving bifunctor
preserves small colimits separately in each variable. -/
theorem preservesSmallColimitsSeparately_comp {C C' E D : SSet.{v}}
    {T : C ⊗ C' ⟶ E} (hT : PreservesSmallColimitsSeparately.{u, v} T)
    {G : E ⟶ D} (hG : PresheafAmbient.PreservesSmallColimits.{u, v} G) :
    PreservesSmallColimitsSeparately.{u, v} (T ≫ G) := by
  refine ⟨fun c' ↦ ?_, fun c ↦ ?_⟩
  · have h : sliceLeft (T ≫ G) c' = sliceLeft T c' ≫ G := by
      unfold sliceLeft
      rw [Category.assoc]
    have h1 : PresheafAmbient.PreservesSmallColimits.{u, v} (sliceLeft T c') := hT.1 c'
    rw [h]
    intro K _ q hq
    rw [← Category.assoc]
    exact hG (q ≫ sliceLeft T c') (h1 q hq)
  · have h : sliceRight (T ≫ G) c = sliceRight T c ≫ G := by
      unfold sliceRight
      rw [Category.assoc]
    have h1 : PresheafAmbient.PreservesSmallColimits.{u, v} (sliceRight T c) := hT.2 c
    rw [h]
    intro K _ q hq
    rw [← Category.assoc]
    exact hG (q ≫ sliceRight T c) (h1 q hq)

/-- Precomposition with a separately small-colimit-preserving bifunctor
`T : P(A) × P(B) ⟶ P(A × B)`, as a map `Fun^L(P(A × B), D) ⟶ Fun^{L,L}(P(A) × P(B), D)`. -/
def tensorPrecomp {A B : SSet.{u}}
    {T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
      PresheafAmbient.presheaves.{u, w} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T) (D : SSet.{max (u + 1) w}) :
    (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} (A ⊗ B)) D :
        SSet.{max (u + 1) w}) ⟶
      (funLL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A)
        (PresheafAmbient.presheaves.{u, w} B) D : SSet.{max (u + 1) w}) :=
  Subcomplex.lift ((funL.{u, max (u + 1) w} _ D).ι ≫ (pre T).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change PreservesColimitsSeparatelyIndexedBy smallShapes.{u, max (u + 1) w}
      ((functionSpaceVertexEquiv _ D).symm (((pre T).app D).app (op ⦋0⦌) x.val))
    have hx : PresheafAmbient.PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv _ D).symm x.val) := by
      rw [← functionSpaceVertexEquiv_mem_funL, Equiv.apply_symm_apply]
      exact x.property
    have hEq : (functionSpaceVertexEquiv _ D).symm (((pre T).app D).app (op ⦋0⦌) x.val) =
        T ≫ (functionSpaceVertexEquiv _ D).symm x.val := by
      have h := functionSpaceVertexEquiv_pre T ((functionSpaceVertexEquiv _ D).symm x.val)
      rw [Equiv.apply_symm_apply] at h
      rw [h, Equiv.symm_apply_apply]
    rw [hEq, ← preservesSmallColimitsSeparately_iff_indexedBy]
    exact preservesSmallColimitsSeparately_comp hT hx)

@[reassoc]
theorem tensorPrecomp_ι {A B : SSet.{u}}
    {T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
      PresheafAmbient.presheaves.{u, w} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T) (D : SSet.{max (u + 1) w}) :
    tensorPrecomp.{u, w} hT D ≫ (funLL.{u, max (u + 1) w} _ _ D).ι =
      (funL.{u, max (u + 1) w} _ D).ι ≫ (pre T).app D :=
  Subcomplex.lift_ι _ _

/-- On vertices, `tensorPrecomp hT` sends a small-colimit-preserving functor `G` out of
`P(A × B)` to the bifunctor `T ≫ G`. -/
theorem tensorPrecomp_vertex {A B : SSet.{u}}
    {T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
      PresheafAmbient.presheaves.{u, w} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T) {D : SSet.{max (u + 1) w}}
    (G : PresheafAmbient.presheaves.{u, w} (A ⊗ B) ⟶ D)
    (hG : PresheafAmbient.PreservesSmallColimits.{u} G) :
    ((tensorPrecomp.{u, w} hT D).app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv _ D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩).val =
      functionSpaceVertexEquiv _ D (T ≫ G) := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌)
    ⟨functionSpaceVertexEquiv _ D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩)
    (tensorPrecomp_ι.{u, w} hT D)
  exact h.trans (functionSpaceVertexEquiv_pre T G)

private theorem isIso_pre_app_of_isIso {X Y : SSet.{v}} (e : X ≅ Y)
    (D : SSet.{v}) : IsIso ((pre e.hom).app D) :=
  ⟨(pre e.inv).app D, by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]⟩

/-- **Universality of `P(A × B)` (presheaf case of the tensor clause of HTT Remark 5.5.3.9).**
Let `T : P(A) × P(B) ⟶ P(A × B)` preserve small colimits separately in each variable and
restrict along the two printed Yoneda maps to the Yoneda map of `A × B` up to homotopy. Then for
every quasicategory `D` admitting `u`-small colimits, precomposition with `T` is a categorical
equivalence `Fun^L(P(A × B), D) ⟶ Fun^{L,L}(P(A) × P(B), D)`. -/
theorem categoricalEquivalences_tensorPrecomp {A B : SSet.{u}}
    {T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
      PresheafAmbient.presheaves.{u, w} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T)
    (hTy : AreHomotopic
      ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫ T)
      (tensorYoneda.{u, w} A B))
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (tensorPrecomp.{u, w} hT D) := by
  refine categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_bifunctorRestriction.{u, w} A B hD) ?_
  have hcomp : tensorPrecomp.{u, w} hT D ≫ bifunctorRestriction.{u, w} A B D =
      (funL.{u, max (u + 1) w} _ D).ι ≫
        (pre ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫ T)).app D := by
    unfold bifunctorRestriction
    rw [tensorPrecomp_ι_assoc, pre_map, NatTrans.comp_app]
  rw [hcomp]
  have : (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} (A ⊗ B)) D :
      SSet.{max (u + 1) w}).Quasicategory := quasicategory_funL _ D
  have : ((ihom (source.{u, w} A ⊗ source.{u, w} B)).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  rw [categoricalEquivalences_iff_of_areHomotopic
    (AreHomotopic.comp_left _ (PresheafToposCotensors.areHomotopic_pre_app hTy D))]
  have hfac : (funL.{u, max (u + 1) w} _ D).ι ≫ (pre (tensorYoneda.{u, w} A B)).app D =
      funLYonedaRestriction.{u, w} (A ⊗ B) D ≫ (pre (sourceTensorIso.{u, w} A B).hom).app D := by
    unfold funLYonedaRestriction
    rw [pre_map, NatTrans.comp_app, Category.assoc]
  rw [hfac]
  have := isIso_pre_app_of_isIso (sourceTensorIso.{u, w} A B) D
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_funLYonedaRestriction.{u, w} (A ⊗ B) hD)
    (categoricalEquivalences.of_isIso _)

/-- **HTT Remark 5.5.3.9, tensor clause, for presheaf ∞-categories.** `P(A × B)` is a universal
recipient of bifunctors out of `P(A) × P(B)` preserving small colimits separately in each
variable: there is such a bifunctor `T`, restricting to the Yoneda map of `A × B` up to homotopy,
such that for every quasicategory `D` admitting `u`-small colimits precomposition with `T` is a
categorical equivalence `Fun^L(P(A × B), D) ⟶ Fun^{L,L}(P(A) × P(B), D)`. -/
theorem exists_universal_tensorBifunctor (A B : SSet.{u}) :
    ∃ (T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
        PresheafAmbient.presheaves.{u, w} (A ⊗ B))
      (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T),
      AreHomotopic ((PresheafAmbient.yoneda.{u, w} A ⊗ₘ PresheafAmbient.yoneda.{u, w} B) ≫ T)
          (tensorYoneda.{u, w} A B) ∧
        ∀ {D : SSet.{max (u + 1) w}} [D.Quasicategory],
          PresheafAmbient.AdmitsSmallColimits.{u} D →
            categoricalEquivalences (tensorPrecomp.{u, w} hT D) := by
  obtain ⟨T, hT, hTy⟩ := exists_tensorBifunctor.{u, w} A B
  exact ⟨T, hT, hTy, fun hD ↦ categoricalEquivalences_tensorPrecomp hT hTy hD⟩

end

end PresheafTensorProduct

end HigherToposTheory
