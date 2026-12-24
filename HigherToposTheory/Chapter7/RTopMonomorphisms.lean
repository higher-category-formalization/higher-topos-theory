module

public import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter7.CoherentNerveMonomorphisms

/-!
# Monomorphisms of `Cat∞` and `RTop`

A functor `j : C ⟶ D` of ∞-categories which is a monomorphism of simplicial sets and an
isofibration, such as the inclusion of a full subcategory closed under equivalence, is a
monomorphism of the ∞-category `Cat∞`: composition with `j` identifies the Kan complex `Map(A, C)`
of functors and equivalences with a union of connected components of `Map(A, D)`.

The ∞-category `RTop` of HTT Definition 6.3.1.5 is the simplicial subset of the ∞-category of
large ∞-categories with the ∞-topoi as vertices and the direct image functors as edges. A simplex
lies in it as soon as its vertices and edges do. It follows that an edge of `RTop` which is a
monomorphism of the larger ∞-category is a monomorphism of `RTop`. In particular the direct image
functor of a closed subtopos is a monomorphism of `RTop`.

## Main results

- `isMonomorphism_of_map_subcomplex_ι`: monomorphisms of a simplicial subset determined by its
  vertices and edges.
- `catInfinity.isMonomorphism_of_mono_of_isofibration`: monomorphisms of `Cat∞`.
- `ProperGeometricMorphisms.mem_rTop_of_vertices_of_edges`: membership in `RTop`.
- `ProperGeometricMorphisms.isMonomorphism_of_geometricMorphismEdge`: monomorphisms of `RTop`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Subcomplexes determined by their edges -/

private theorem range_le_of_horn_le {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ (n : ℕ) (σ : B _⦋n⦌),
      (∀ i : Fin (n + 1), B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ A.obj (op ⦋0⦌)) →
        (∀ α : ⦋1⦌ ⟶ ⦋n⦌, B.map α.op σ ∈ A.obj (op ⦋1⦌)) → σ ∈ A.obj (op ⦋n⦌))
    {n : ℕ} (hn : 2 < n) (i : Fin (n + 1)) (g : (Δ[n] : SSet.{u}) ⟶ B)
    (hg : Subcomplex.range ((horn n i).ι ≫ g) ≤ A) : Subcomplex.range g ≤ A := by
  have key (m : ℕ) (hm : m + 1 < n) (α : ⦋m⦌ ⟶ ⦋n⦌) :
      B.map α.op (SSet.yonedaEquiv g) ∈ A.obj (op ⦋m⦌) := by
    have h : stdSimplex.objEquiv.symm α ∈ (horn.{u} n i).obj (op ⦋m⦌) := by
      rw [horn_obj_eq_univ i m hm]
      trivial
    refine hg _ ⟨⟨_, h⟩, ?_⟩
    change g.app _ (stdSimplex.objEquiv.symm α) = _
    rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact hA n _ (fun j ↦ key 0 (by omega) _) (fun α ↦ key 1 (by omega) α)

/-- **Monomorphisms of a subcomplex.** Let `A` be a simplicial subset of an ∞-category `B` which is
again an ∞-category and which contains each simplex whose vertices and edges lie in `A`. An edge
of `A` which is a monomorphism of `B` is a monomorphism of `A`. -/
theorem isMonomorphism_of_map_subcomplex_ι {B : SSet.{u}} [B.Quasicategory] (A : B.Subcomplex)
    [(A : SSet.{u}).Quasicategory]
    (hA : ∀ (n : ℕ) (σ : B _⦋n⦌),
      (∀ i : Fin (n + 1), B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ A.obj (op ⦋0⦌)) →
        (∀ α : ⦋1⦌ ⟶ ⦋n⦌, B.map α.op σ ∈ A.obj (op ⦋1⦌)) → σ ∈ A.obj (op ⦋n⦌))
    {x y : (A : SSet.{u}) _⦋0⦌} (f : Edge x y) (h : IsMonomorphism (f.map A.ι)) :
    IsMonomorphism f := by
  have h' := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) (f.map A.ι)).1 h
  refine (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) f).2 ?_
  have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ A)
  have := quasicategory_simplicialOvercategory
    (SSet.const (A.ι.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ B)
  rw [isTruncatedObject_iff_exists_boundary_extension] at h' ⊢
  intro m hm b hb
  let S := pointSliceMap A.ι y
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g, hg⟩ := h' (m + 1) hm (b ≫ S) (by
    change S.app _ (b.app _ _) = _
    rw [hb, pointSliceMap_overcategoryVertex])
  let P := (Δ[0] : SSet.{u})
  let bA := simplicialOvercategoryHomEquiv (SSet.const y : P ⟶ (A : SSet.{u})) _ b
  let G := simplicialOvercategoryHomEquiv (SSet.const (A.ι.app (op ⦋0⦌) y) : P ⟶ B) _ g
  let J := simplicialJoinBifunctor.map ((boundary.{u} (m + 1 + 1)).ι ×ₘ 𝟙 P)
  have hG : J ≫ G.val = bA.val ≫ A.ι := by
    have h₁ := simplicialOvercategoryHomEquiv_naturality
      (SSet.const (A.ι.app (op ⦋0⦌) y) : P ⟶ B) (boundary.{u} (m + 1 + 1)).ι g
    have h₂ := simplicialOvercategoryHomEquiv_change (SSet.const y : P ⟶ (A : SSet.{u})) (𝟙 P) A.ι
      ((Category.id_comp _).trans (SSet.const_comp _ _)) b
    have h₃ : simplicialJoinBifunctor.map (𝟙 (∂Δ[m + 1 + 1] : SSet.{u}) ×ₘ 𝟙 P) = 𝟙 _ := by
      rw [← prod_id, CategoryTheory.Functor.map_id]
    refine (h₁.symm.trans ?_).trans (h₂.trans ((congrArg (· ≫ bA.val ≫ A.ι) h₃).trans
      (Category.id_comp _)))
    rw [hg]
    rfl
  let P' : SSet.{u} := Δ[0]
  let Gv : LeanFormalizations.Quasicategories.simplicialJoin (Δ[m + 1 + 1] : SSet.{u}) P' ⟶ B :=
    G.val
  let bv : LeanFormalizations.Quasicategories.simplicialJoin (∂Δ[m + 1 + 1] : SSet.{u}) P' ⟶
    (A : SSet.{u}) := bA.val
  have hG' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((boundary.{u} (m + 1 + 1)).ι ×ₘ 𝟙 P') ≫ Gv = bv ≫ A.ι := hG
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (m + 1 + 1) 0
  have hr : Subcomplex.range Gv ≤ A := by
    have h₀ : Subcomplex.range (e.inv ≫ Gv) ≤ A := by
      refine range_le_of_horn_le A hA (by omega) (Fin.last (m + 1 + 2)) _ ?_
      have h₁ : (horn (m + 1 + 2) (Fin.last (m + 1 + 2))).ι ≫ e.inv ≫ Gv =
          ((suffixPointJoinBoundaryIso.{u} (m + 1)).inv ≫ bv) ≫ A.ι := by
        rw [Category.assoc, Iso.eq_inv_comp, suffixPointJoinBoundaryIso_hom_ι_assoc]
        exact (congrArg _ (Iso.hom_inv_id_assoc e Gv)).trans hG'
      rw [h₁]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    have h₁ : Gv = e.hom ≫ e.inv ≫ Gv := (Iso.hom_inv_id_assoc _ _).symm
    rw [h₁]
    exact (Subfunctor.range_comp_le _ _).trans h₀
  replace hr : Subcomplex.range G.val ≤ A := hr
  refine ⟨(simplicialOvercategoryHomEquiv (SSet.const y : P ⟶ (A : SSet.{u})) _).symm
    ⟨Subcomplex.lift G.val hr, ?_⟩, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, SSet.const_comp]
    exact G.property
  · apply (simplicialOvercategoryHomEquiv (SSet.const y : P ⟶ (A : SSet.{u})) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← cancel_mono A.ι,
      Category.assoc, Subcomplex.lift_ι]
    exact hG

/-! ### Monomorphisms of `Cat∞` -/

private theorem simplicialULiftExpComparison_post (X : SSet.{u}) {Y Z : SSet.{u}} (f : Y ⟶ Z) :
    simplicialULiftExpComparison.{u, u + 1} X Y ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj X)).map ((SSet.uliftFunctor.{u + 1, u}).map f) =
      (SSet.uliftFunctor.{u + 1, u}).map ((ihom X).map f) ≫
        simplicialULiftExpComparison.{u, u + 1} X Z := by
  unfold simplicialULiftExpComparison
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ihom.ev_naturality]

private theorem enrichedHomPostcompose_homInclusion (A : SmallQuasicategory.{u})
    {C D : SmallQuasicategory.{u}} (j : C.1 ⟶ D.1) :
    enrichedHomPostcompose (C := catInfinitySimplicial.{u}) A (catInfinity.homPointEquiv C D j) ≫
        catInfinity.homInclusion A D =
      catInfinity.homInclusion A C ≫ (ihom (catInfinity.lift A)).map
        ((SSet.uliftFunctor.{u + 1, u}).map j) := by
  let L := catInfinity.lift
  let u := catInfinity.homPointEquiv C D j
  let hC := catInfinity.homInclusion A C
  have h₁ : hC ⊗ₘ curry' ((SSet.uliftFunctor.{u + 1, u}).map j) =
      hC ▷ _ ≫ _ ◁ curry' ((SSet.uliftFunctor.{u + 1, u}).map j) := tensorHom_def _ _
  calc
    _ = (ρ_ _).inv ≫ _ ◁ u ≫ eComp SSet.{u + 1} A C D ≫ catInfinity.homInclusion A D := by
      refine (congrArg (· ≫ catInfinity.homInclusion A D)
        (enrichedHomPostcompose_formula (C := catInfinitySimplicial.{u}) A u)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = (ρ_ _).inv ≫ (hC ⊗ₘ curry' ((SSet.uliftFunctor.{u + 1, u}).map j)) ≫
        MonoidalClosed.comp (L A) (L C) (L D) := by
      rw [catInfinity.eComp_homInclusion, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, catInfinity.homPointEquiv_homInclusion]
    _ = _ := by
      rw [h₁, Category.assoc, whiskerLeft_curry'_comp, MonoidalCategory.whiskerRight_id]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rfl

private theorem eq_comp_of_cores {M N M' N' F G : SSet.{u}} (eM : M ≅ M') (eN : N ≅ N')
    {k : M ⟶ N} {k' : M' ⟶ N'} {a : M' ⟶ F} {b : N' ⟶ G} {r : F ⟶ G} {i : M ⟶ F} {j : N ⟶ G}
    [Mono j] (hi : eM.hom ≫ a = i) (hj : eN.hom ≫ b = j) (h : k ≫ j = i ≫ r)
    (h' : a ≫ r = k' ≫ b) : k = eM.hom ≫ k' ≫ eN.inv := by
  rw [← cancel_mono j, h, ← hi, ← hj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h']

private theorem fibration_iso_comp_iso {M N M' N' : SSet.{u}} (eM : M ≅ M') (eN : N ≅ N')
    (k : M' ⟶ N') [HomotopicalAlgebra.Fibration k] :
    HomotopicalAlgebra.Fibration (eM.hom ≫ k ≫ eN.inv) := inferInstance

private theorem mono_homInclusion_comp (A : SmallQuasicategory.{u}) {C D : SmallQuasicategory.{u}}
    (k : catInfinity.lift C ⟶ catInfinity.lift D) [Mono k] :
    Mono (catInfinity.homInclusion A C ≫ (ihom (catInfinity.lift A)).map k) :=
  @mono_comp _ _ _ _ _ (catInfinity.homInclusion A C) inferInstance _
    (inferInstanceAs (Mono ((ihom (catInfinity.lift A)).map k)))

set_option backward.isDefEq.respectTransparency false in
private theorem quasicategoryIsofibrations_ihom_map {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : quasicategoryIsofibrations p) (K : SSet.{u}) :
    quasicategoryIsofibrations ((ihom K).map p) :=
  quasicategoryIsofibrations_leibnizCotensor hp
    (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to K) p initialIsInitial)

/-- **Monomorphisms of `Cat∞`.** Let `j : C ⟶ D` be a functor of small ∞-categories which is a
monomorphism of simplicial sets and an isofibration, for example the inclusion of a full
subcategory closed under equivalence. Then `j` is a monomorphism of the ∞-category `Cat∞`. -/
theorem catInfinity.isMonomorphism_of_mono_of_isofibration {C D : SmallQuasicategory.{u}}
    (j : C.1 ⟶ D.1) [Mono j] (hj : quasicategoryIsofibrations j) {x y : catInfinity.{u} _⦋0⦌}
    (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = ((catInfinity.edgeEquiv C D).symm j).val) :
    IsMonomorphism e := by
  have hL : Mono ((SSet.uliftFunctor.{u + 1, u}).map j) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    refine (mono_iff_injective _).2 fun a b h ↦ ULift.down_injective ?_
    exact (mono_iff_injective (j.app n)).1 inferInstance (congrArg ULift.down h)
  have hiso (A : SmallQuasicategory.{u}) :
      enrichedHomPostcompose (C := catInfinitySimplicial.{u}) A (catInfinity.homPointEquiv C D j) =
        (catInfinity.homIsoULiftEquivalenceCore A C).hom ≫
          (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCoreMap ((ihom A.1).map j)) ≫
            (catInfinity.homIsoULiftEquivalenceCore A D).inv := by
    have := D.2
    refine eq_comp_of_cores (catInfinity.homIsoULiftEquivalenceCore A C)
      (catInfinity.homIsoULiftEquivalenceCore A D)
      (catInfinity.homIsoULiftEquivalenceCore_hom_comp A C)
      (catInfinity.homIsoULiftEquivalenceCore_hom_comp A D)
      (enrichedHomPostcompose_homInclusion A j) ?_
    rw [Category.assoc, simplicialULiftExpComparison_post,
      ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      equivalenceCoreMap_ι]
  refine isMonomorphism_of_coherentNerveEdgeOfPoint (C := catInfinitySimplicial.{u})
    (fun A B ↦ catInfinity.kanComplex_hom A B) (catInfinity.homPointEquiv C D j) (fun A ↦ ?_)
    (fun A ↦ ?_) e ?_
  · have h := enrichedHomPostcompose_homInclusion A j
    have : Mono (enrichedHomPostcompose (C := catInfinitySimplicial.{u}) A
        (catInfinity.homPointEquiv C D j) ≫ catInfinity.homInclusion A D) := by
      rw [h]
      exact mono_homInclusion_comp A _
    exact mono_of_mono _ (catInfinity.homInclusion A D)
  · have := D.2
    have := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
      (quasicategoryIsofibrations_ihom_map hj A.1)
    have := SplitUniverseQuillen.fibration_ulift.{u, u + 1} (equivalenceCoreMap ((ihom A.1).map j))
    rw [hiso A]
    exact fibration_iso_comp_iso _ _ _
  · exact he.trans (congrArg Subtype.val (coherentNerveEdgeOfPoint_eq
      (C := catInfinitySimplicial.{u}) (catInfinity.homPointEquiv C D j)).symm)

/-! ### Monomorphisms of `RTop` -/

namespace ProperGeometricMorphisms

/-- A simplex of `Cat∞` lies in `RTop` as soon as its vertices and edges do. -/
theorem mem_rTop_of_vertices_of_edges {n : ℕ} (σ : (largeCatInfinity.{u}) _⦋n⦌)
    (hv : ∀ i : Fin (n + 1),
      (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ rTop.{u}.obj (op ⦋0⦌))
    (he : ∀ α : ⦋1⦌ ⟶ ⦋n⦌, (largeCatInfinity.{u}).map α.op σ ∈ rTop.{u}.obj (op ⦋1⦌)) :
    σ ∈ rTop.{u}.obj (op ⦋n⦌) := by
  refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
  · have h := (hv i).1 0
    have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    simp only [h₀, op_id, CategoryTheory.Functor.map_id] at h
    exact h
  · have h := (he α).2 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id] at h
    exact h

/-- **Monomorphisms of `RTop`.** Let `p_* : X ⟶ Y` be a geometric morphism whose underlying functor
is a monomorphism of simplicial sets and an isofibration, for example the inclusion of a closed
subtopos. Then `p_*` is a monomorphism of the ∞-category `RTop`. -/
theorem isMonomorphism_of_geometricMorphismEdge {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) [Mono p.pushforward]
    (hp : quasicategoryIsofibrations p.pushforward) {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge x y) (he : SSet.yonedaEquiv.symm e.edge = geometricMorphismEdge p) :
    IsMonomorphism e := by
  refine isMonomorphism_of_map_subcomplex_ι rTop.{u}
    (fun _ ↦ mem_rTop_of_vertices_of_edges) e ?_
  have : Mono (X := (toSmallQuasicategory p.sourceTopos).1)
    (Y := (toSmallQuasicategory p.targetTopos).1) p.pushforward := ‹_›
  refine catInfinity.isMonomorphism_of_mono_of_isofibration
    (C := toSmallQuasicategory p.sourceTopos) (D := toSmallQuasicategory p.targetTopos)
    p.pushforward (hj := hp) _ ?_
  rw [← geometricMorphismEdge_ι, ← he, SSet.yonedaEquiv_symm_comp]
  rfl

end ProperGeometricMorphisms

end

end HigherToposTheory
