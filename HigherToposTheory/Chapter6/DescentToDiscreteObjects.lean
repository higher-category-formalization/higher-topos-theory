module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Descent of morphisms to discrete objects along effective epimorphisms

Let `T` be a `0`-truncated object of a quasicategory `C`. The file `MapsToDiscreteObjects` shows
that morphisms from a colimit to `T` are determined in the homotopy category by their composites
with the legs. Here we prove the matching existence statements.

- `IsColimitDiagram.exists_homMk_colimitConeLeg_comp_eq`: every family of morphisms `d k ⟶ T` in
  the homotopy category which is compatible with the edges of the diagram `d` comes from a morphism
  from the colimit of `d` to `T`.
- `IsEffectiveEpimorphism.exists_homMk_comp_eq`: let `f : x ⟶ y` be an effective epimorphism and
  let `g : x ⟶ T` be a morphism of the homotopy category such that `a ≫ f = b ≫ f` implies
  `a ≫ g = b ≫ g`. Then `g` factors through `f`.

For the first statement, a compatible family is a morphism from `d` to the constant diagram at `T`
in the homotopy category of `Fun(K, C)`, since `T` is `0`-truncated. Such a morphism is a cone under
`d`, and it extends to the colimit cone. For the second one, all legs of a Čech nerve of `f` factor
through `x`, and any two such factorizations have the same composite with `f`.

These statements are used for
[HTT Proposition
7.2.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741) (April 9, 2017,
printed p. 723). They are not numbered in HTT.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- Every morphism from `p` to a constant diagram comes from a cone under `p`. -/
private theorem exists_homMk_coneFiberEdge_eq [C.Quasicategory] (p : K ⟶ C) (T : C _⦋0⦌)
    (h : Edge (functionSpaceVertexEquiv K C p) (functionSpaceVertexEquiv K C (SSet.const T))) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const T),
      homMk (coneFiberEdge p T v) = homMk h := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (fatUndercategoryFiber p (SSet.const T)).KanComplex := kanComplex_fatUndercategoryFiber p _
  let : (diagramMappingSpaceToConstant p T).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
  let c := fatUndercategoryFiberComparison p (SSet.const T)
  let i := (fatUndercategoryFiberIsoMappingSpaceToConstant p T).hom
  have hc : Function.Bijective (mapπ₀ c) := bijective_mapπ₀_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p _)
  have hi : Function.Bijective (mapπ₀ i) := bijective_mapπ₀_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms i (MorphismProperty.of_isIso _ _))
  obtain ⟨y, hy⟩ := (LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv
    _ _).surjective (homMk h)
  obtain ⟨y, rfl⟩ := hi.2 y
  obtain ⟨y, rfl⟩ := hc.2 y
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective y
  exact ⟨v, (LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk _).symm.trans
    hy⟩

/-- **Morphisms from a colimit to a discrete object.** Let `q` be a colimit cone on a diagram `d` in
a quasicategory and let `T` be a `0`-truncated object. A family of morphisms `d k ⟶ T` in the
homotopy category which is compatible with the edges of the diagram comes from a morphism from the
cone point to `T`. It is unique by `IsColimitDiagram.homMk_eq_of_isTruncatedObject`. -/
theorem IsColimitDiagram.exists_homMk_colimitConeLeg_comp_eq [C.Quasicategory]
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hq : IsColimitDiagram q) {T : C _⦋0⦌}
    (hT : IsTruncatedObject 0 T)
    (t : ∀ k : K _⦋0⦌, HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) k) ⟶
      HomotopyCategory.mk T)
    (ht : ∀ ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), homMk (e.map (colimitConeDiagram q)) ≫ t k' = t k) :
    ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk T,
      ∀ k, homMk (colimitConeLeg q k) ≫ χ = t k := by
  let r := simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const T)
  let x₁ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))
  obtain ⟨h, hh⟩ := exists_edge_functionSpace_of_natural (colimitConeDiagram q) (SSet.const T)
    (fun x ↦ (const_app_vertex T x).symm ▸ hT)
    (fun k ↦ t k ≫ eqToHom (congrArg _ (const_app_vertex T k).symm)) fun k k' e ↦ by
      obtain ⟨h', he⟩ := homMk_map_const T e
      rw [he, Category.assoc, eqToHom_trans, ← Category.assoc, ht]
  obtain ⟨v₀, hv₀⟩ := exists_homMk_coneFiberEdge_eq _ T h
  have hr : Function.Bijective (mapπ₀ r) :=
    bijective_mapπ₀_of_homotopyInverse ((isColimitDiagram_iff_coneFiberRestriction q).1 hq T)
  obtain ⟨y, hy⟩ := hr.2 (π₀.mk (SSet.yonedaEquiv v₀))
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective y
  have hv : homMk (coneFiberEdge _ T (v ≫ r)) = homMk h :=
    ((homMk_coneFiberEdge_eq_iff _ T (v ≫ r) v₀).2
      ((congrArg π₀.mk (SSet.yonedaEquiv_comp v r)).trans hy)).trans hv₀
  have hres (k : K _⦋0⦌) : (functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k).edge =
      (functionSpaceEdgeValue (coneFiberEdge q T v)
        ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)).edge := by
    rw [functionSpaceEdgeValue_coneFiberEdge, functionSpaceEdgeValue_coneFiberEdge,
      thinConeProbe_restrict, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      prod_comp, Category.comp_id, SSet.const_comp]
  let χ : Edge (colimitConeApex q) T :=
    (functionSpaceEdgeValue (coneFiberEdge q T v) x₁).ofEq (SSet.yonedaEquiv_comp _ _).symm
      (const_app_vertex T x₁)
  refine ⟨homMk χ, fun k ↦ ?_⟩
  -- The value at `k` of the extended cone is `t k`.
  let m : Edge ((colimitConeDiagram q).app (op ⦋0⦌) k) T :=
    (functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k).ofEq rfl (const_app_vertex T k)
  have hm : homMk m = t k := by
    have h₁ := homMk_reindex (e := functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k) (e' := m)
      rfl (const_app_vertex T k) rfl
    rw [homMk_functionSpaceEdgeValue_eq hv, hh, eqToHom_refl, Category.id_comp, cancel_mono] at h₁
    exact h₁.symm
  have hn := functionSpaceEdgeValue_naturality (coneFiberEdge q T v) (rightConeEdge k)
  obtain ⟨h₁, h₂⟩ := homMk_map_const T (rightConeEdge k)
  let m' := (functionSpaceEdgeValue (coneFiberEdge q T v)
    ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)).ofEq rfl
      ((const_app_vertex T _).trans (const_app_vertex T x₁).symm)
  rw [← hm]
  refine homMk_triangle_congr (m := m') rfl rfl (hres k).symm (hn.trans ?_)
  have h₃ := homMk_reindex (e := functionSpaceEdgeValue (coneFiberEdge q T v)
    ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)) (e' := m') rfl
      ((const_app_vertex T _).trans (const_app_vertex T x₁).symm) rfl
  rw [h₂]
  exact (congrArg (· ≫ eqToHom h₁) h₃).trans (by simp)

/-- **Descent of morphisms to a discrete object.** Let `f : x → y` be an effective epimorphism of a
quasicategory and let `T` be a `0`-truncated object. Let `g : x → T` be a morphism of the homotopy
category with `a ≫ g = b ≫ g` for all `a` and `b` with `a ≫ f = b ≫ f`. Then `g` factors through
`f`. The factorization is unique by `IsEffectiveEpimorphism.injective_homMk_comp`. -/
theorem IsEffectiveEpimorphism.exists_homMk_comp_eq [C.Quasicategory] {x y T : C _⦋0⦌}
    {f : Edge x y} (hf : IsEffectiveEpimorphism f) (hT : IsTruncatedObject 0 T)
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk T)
    (hg : ∀ (w : C _⦋0⦌) (a b : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x),
      a ≫ homMk f = b ≫ homMk f → a ≫ g = b ≫ g) :
    ∃ χ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk T, homMk f ≫ χ = g := by
  obtain ⟨V, hV, hres⟩ := hf
  let q := augmentedSimplicialObjectConeEquiv C V
  let k₀ := CechTruncation.degreeVertex.{u} 0
  have hleg : (colimitConeLeg q k₀).edge = f.edge := by
    rw [colimitConeLeg_edge, ← hV.2, ← SSet.yonedaEquiv.symm.injective.eq_iff,
      Equiv.symm_apply_apply, ← augmentationEdgeMap_comp,
      ← CechTruncation.joinEdge_degreeVertex_zero_augmentation]
    simp only [q, k₀, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
  obtain rfl : y = colimitConeApex q := by
    rw [← f.tgt_eq, ← hleg, (colimitConeLeg q k₀).tgt_eq]
  obtain rfl : x = (colimitConeDiagram q).app (op ⦋0⦌) k₀ := by
    rw [← f.src_eq, ← hleg, (colimitConeLeg q k₀).src_eq]
  obtain rfl : colimitConeLeg q k₀ = f := Edge.ext hleg
  -- All legs of the Čech nerve factor through `f`.
  let e (k) : Edge k k₀ := (CechTruncation.nonempty_edge_degreeVertex_zero k).some
  obtain ⟨χ, hχ⟩ := hres.exists_homMk_colimitConeLeg_comp_eq hT
    (fun k ↦ homMk ((e k).map (colimitConeDiagram q)) ≫ g) fun k k' a ↦ by
      rw [← Category.assoc]
      apply hg
      rw [Category.assoc, homMk_map_comp_homMk_colimitConeLeg, homMk_map_comp_homMk_colimitConeLeg,
        homMk_map_comp_homMk_colimitConeLeg]
  refine ⟨χ, (hχ k₀).trans ?_⟩
  refine (hg _ _ (𝟙 _) ?_).trans (Category.id_comp g)
  rw [homMk_map_comp_homMk_colimitConeLeg, Category.id_comp]

end

end HigherToposTheory
