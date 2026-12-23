module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Jointly conservative families of functors

A family of functors `G i : D ⟶ E i` is jointly conservative if a morphism of `D` whose images under
all `G i` are equivalences is an equivalence. Such a family detects the colimits and the limits of
`D` that all `G i` preserve (`JointlyConservative.isColimitDiagram`,
`JointlyConservative.isLimitDiagram`). For an ∞-topos `D` it follows that a functor into `D`
preserves small colimits and finite limits as soon as its composites with the `G i` do
(`JointlyConservative.isLTopMorphism`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem isInitial_of_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsInitial C x) (ed : Edge x y) (hed : IsIso (homMk ed)) : IsInitial C y := by
  have h := (areHomotopic_const_of_isIso ed hed).comp_left (stdSimplex.δ (0 : Fin 2))
  rw [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, ed.tgt_eq,
    show SSet.yonedaEquiv.symm y = SSet.const y from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])] at h
  have hv (z : C _⦋0⦌) : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
      SSet.const z) = z := by rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram (SSet.const x : simplicialRightCone (⊥_ SSet.{u}) ⟶ C) := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).2 ?_
    exact (hv x).symm ▸ hx
  have h' := (isColimitDiagram_iff_of_areHomotopic
    (h.comp_left (stdSimplex.isTerminalObj₀.from (simplicialRightCone (⊥_ SSet.{u}))))).1 (by
      rwa [SSet.comp_const])
  rw [SSet.comp_const] at h'
  have hi := (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1 h'
  exact hv y ▸ hi

/-- A family of functors out of an ∞-category is jointly conservative if a morphism whose images
under all functors of the family are equivalences is an equivalence. -/
@[expose] def JointlyConservative {ι : Type w} {D : SSet.{u}} {E : ι → SSet.{u}}
    (G : ∀ i, D ⟶ E i) : Prop :=
  ∀ s : (Δ[1] : SSet.{u}) ⟶ D, (∀ i, IsEquivalenceEdge (s ≫ G i)) → IsEquivalenceEdge s

variable {ι : Type w} {D : SSet.{u}} {E : ι → SSet.{u}} {G : ∀ i, D ⟶ E i}

private theorem JointlyConservative.isIso_homMk [D.Quasicategory] [∀ i, (E i).Quasicategory]
    (hG : JointlyConservative G) {U : SSet.{u}} [U.Quasicategory] {V : ι → SSet.{u}}
    [∀ i, (V i).Quasicategory] (π : U ⟶ D) (π' : ∀ i, V i ⟶ E i) (Φ : ∀ i, U ⟶ V i)
    (hΦ : ∀ i, Φ i ≫ π' i = π ≫ G i) {x y : U _⦋0⦌} (e : Edge x y)
    (h : ∀ i, IsIso (homMk (e.map (Φ i)))) : IsIso (homMk (e.map π)) := by
  have hs := hG (SSet.yonedaEquiv.symm (e.map π).edge) fun i ↦ by
    have := h i
    have hi : IsIso (homMk ((e.map (Φ i)).map (π' i))) :=
      inferInstanceAs (IsIso ((mapHomotopyCategory (π' i)).map (homMk (e.map (Φ i)))))
    refine isIso_homMk_of_edge_eq _ _ ?_ hi
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hΦ i) (op ⦋1⦌)) e.edge
  exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, Equiv.apply_symm_apply]) hs

/-- Let `G` be a jointly conservative family of functors, and let `q` be a colimit cone that all
of them preserve. A cone `c` on the same diagram is a colimit cone as soon as its images are. -/
theorem JointlyConservative.isColimitDiagram [D.Quasicategory] [∀ i, (E i).Quasicategory]
    (hG : JointlyConservative G) {K : SSet.{u}} {q c : simplicialRightCone K ⟶ D}
    (hqc : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ c)
    (hq : IsColimitDiagram q) (hqG : ∀ i, IsColimitDiagram (q ≫ G i))
    (hcG : ∀ i, IsColimitDiagram (c ≫ G i)) : IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hqc⟩
  let y : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have := quasicategory_simplicialUndercategory p
  have hV : ∀ i, (simplicialUndercategory (p ≫ G i)).Quasicategory :=
    fun i ↦ quasicategory_simplicialUndercategory (p ≫ G i)
  have hx : IsInitial _ x := (isInfinityColimit_iff_isColimitDiagram p x).2 (by
    rwa [Equiv.apply_symm_apply])
  suffices hy : IsInitial _ y by
    have h := (isInfinityColimit_iff_isColimitDiagram p y).1 hy
    rwa [Equiv.apply_symm_apply] at h
  have key (z) (hz : ∀ i, IsColimitDiagram ((simplicialUndercategoryVertexEquiv p z).val ≫ G i))
      (i) : IsInitial _ ((simplicialUndercategoryPostcomp p (G i)).app (op ⦋0⦌) z) :=
    (isInfinityColimit_iff_isColimitDiagram (p ≫ G i) _).2 (by
      rw [simplicialUndercategoryVertexEquiv_postcomp]; exact hz i)
  obtain ⟨e', h₁, h₀⟩ := IsInitial.exists_hom hx y
  let e : Edge x y := Edge.mk e' h₁ h₀
  refine isInitial_of_iso hx e (isIso_homMk_of_isLeftFibration _
    (isLeftFibration_simplicialUndercategoryProjection p) e
    (hG.isIso_homMk _ (fun i ↦ simplicialUndercategoryProjection (p ≫ G i))
      (fun i ↦ simplicialUndercategoryPostcomp p (G i))
      (fun i ↦ simplicialUndercategoryChange_projection _ _ _ _) e fun i ↦ ?_))
  obtain ⟨tx⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2
    (key x (fun i ↦ by rw [Equiv.apply_symm_apply]; exact hqG i) i)).isInitial_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2
    (key y (fun i ↦ by rw [Equiv.apply_symm_apply]; exact hcG i) i)).isInitial_homotopyCategory
  exact isIso_of_isInitial tx ty _

/-- Let `G` be a jointly conservative family of functors, and let `q` be a limit cone that all
of them preserve. A cone `c` on the same diagram is a limit cone as soon as its images are. -/
theorem JointlyConservative.isLimitDiagram [D.Quasicategory] [∀ i, (E i).Quasicategory]
    (hG : JointlyConservative G) {K : SSet.{u}} {q c : simplicialLeftCone K ⟶ D}
    (hqc : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ c)
    (hq : IsLimitDiagram q) (hqG : ∀ i, IsLimitDiagram (q ≫ G i))
    (hcG : ∀ i, IsLimitDiagram (c ≫ G i)) : IsLimitDiagram c := by
  let p := simplicialLeftConeDiagram.app K ≫ c
  let x : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hqc⟩
  let y : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have := quasicategory_simplicialOvercategory p
  have hV : ∀ i, (simplicialOvercategory (p ≫ G i)).Quasicategory :=
    fun i ↦ quasicategory_simplicialOvercategory (p ≫ G i)
  have hx : IsFinal _ x := (isInfinityLimit_iff_isLimitDiagram p x).2 (by
    rwa [Equiv.apply_symm_apply])
  suffices hy : IsFinal _ y by
    have h := (isInfinityLimit_iff_isLimitDiagram p y).1 hy
    rwa [Equiv.apply_symm_apply] at h
  have key (z) (hz : ∀ i, IsLimitDiagram ((simplicialOvercategoryVertexEquiv p z).val ≫ G i))
      (i) : IsFinal _ ((simplicialOvercategoryPostcomp p (G i)).app (op ⦋0⦌) z) :=
    (isInfinityLimit_iff_isLimitDiagram (p ≫ G i) _).2 (by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact hz i)
  obtain ⟨e', h₁, h₀⟩ := IsFinal.exists_hom hx y
  let e : Edge y x := Edge.mk e' h₁ h₀
  have he : IsIso (homMk e) := isIso_homMk_of_isRightFibration _
    (isRightFibration_simplicialOvercategoryProjection p) e
    (hG.isIso_homMk _ (fun i ↦ simplicialOvercategoryProjection (p ≫ G i))
      (fun i ↦ simplicialOvercategoryPostcomp p (G i))
      (fun i ↦ simplicialOvercategoryPostcomp_projection _ _) e fun i ↦ by
        obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (key x
          (fun i ↦ by rw [Equiv.apply_symm_apply]; exact hqG i) i)).isTerminal_homotopyCategory
        obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (key y
          (fun i ↦ by rw [Equiv.apply_symm_apply]; exact hcG i) i)).isTerminal_homotopyCategory
        exact isIso_of_isTerminal ty tx _)
  exact (isTruncatedObject_neg_two_iff_isFinal y).1 ((isTruncatedObject_iff_of_iso
    (asIso (homMk e)) (-2)).2 ((isTruncatedObject_neg_two_iff_isFinal x).2 hx))

/-- Let `G` be a jointly conservative family of functors out of an ∞-topos that preserve small
colimits and finite limits. A functor `f` into this ∞-topos preserves small colimits and finite
limits as soon as all its composites with the functors `G i` do. -/
theorem JointlyConservative.isLTopMorphism {D : SSet.{u + 1}} {E : ι → SSet.{u + 1}}
    {G : ∀ i, D ⟶ E i} [D.Quasicategory] [∀ i, (E i).Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D)
    (hG : JointlyConservative G) (hGL : ∀ i, IsLTopMorphism.{u} (G i)) {Z : SSet.{u + 1}}
    (f : Z ⟶ D) (h : ∀ i, IsLTopMorphism.{u} (f ≫ G i)) : IsLTopMorphism.{u} f := by
  constructor
  · intro K _ c hc
    obtain ⟨q, hqc, hq⟩ := admitsSmallColimitsOfSize_of_isInfinityTopos hD K
      (simplicialRightConeDiagram.app K ≫ c ≫ f)
    exact hG.isColimitDiagram hqc hq (fun i ↦ (hGL i).1 q hq) fun i ↦
      (congrArg IsColimitDiagram (Category.assoc c f (G i))).mpr ((h i).1 c hc)
  · intro K _ c hc
    let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    obtain ⟨q, hqc, hq⟩ := admitsSmallLimitsOfSize_of_isInfinityTopos hD K
      (simplicialLeftConeDiagram.app K ≫ c ≫ f)
    exact hG.isLimitDiagram hqc hq (fun i ↦ (hGL i).2 K q hq) fun i ↦
      (congrArg IsLimitDiagram (Category.assoc c f (G i))).mpr ((h i).2 K c hc)

end

end HigherToposTheory
