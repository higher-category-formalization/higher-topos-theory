module

public import HigherToposTheory.Chapter7.ArrowsOverEdge
public import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter6.NTopoi

/-!
# The fibres of the arrows over an edge

Let `e : z₀ ⟶ z₁` be an edge of a quasicategory `C`, and let `ArrowsOver e` be the quasicategory of
the arrows with target over `e`. It contains the slices over `z₀` and `z₁` as its fibres, by
`ArrowsOver.ofSource e` and `ArrowsOver.ofTarget e`. We prove two facts on its homotopy category.

- `ArrowsOver.bijective_map_ofSource`: the slice over `z₀` is a full subcategory.
- `ArrowsOver.bijective_homMk_comp_ofTarget`: if `K : u ⟶ v` is a coCartesian morphism from the
  slice over `z₀` to the slice over `z₁`, then the morphisms from `u` to an object `w` of the slice
  over `z₁` are the composites of `K` with a unique morphism `v ⟶ w` over `z₁`.

`homotopyCategoryMap F` is the action of a map `F` of simplicial sets on the morphisms of the
homotopy categories.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The map induced by a map of simplicial sets on morphisms between classes of vertices in the
homotopy categories. -/
@[expose]
def homotopyCategoryMap {A B : SSet.{u}} (F : A ⟶ B) {a b : A _⦋0⦌}
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    HomotopyCategory.mk (F.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌) b) :=
  (mapHomotopyCategory F).map φ

/-- The map induced on the class of an edge. -/
theorem homotopyCategoryMap_homMk {A B : SSet.{u}} (F : A ⟶ B) {a b : A _⦋0⦌} (f : Edge a b) :
    homotopyCategoryMap F (homMk f) = homMk (f.map F) := rfl

/-- The induced map is compatible with composition. -/
theorem homotopyCategoryMap_comp {A B : SSet.{u}} (F : A ⟶ B) {a b c : A _⦋0⦌}
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    homotopyCategoryMap F (φ ≫ ψ) = homotopyCategoryMap F φ ≫ homotopyCategoryMap F ψ :=
  (mapHomotopyCategory F).map_comp φ ψ

variable {C : SSet.{u}} {z₀ z₁ : C _⦋0⦌} {e : Edge z₀ z₁}

namespace ArrowsOver

/-- An equivalence from the slice over an endpoint of `e` to the fibre of the arrows over `e`. -/
private theorem categoricalEquivalences_lift [C.Quasicategory] {z : C _⦋0⦌} (i : Fin 2)
    (hz : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = z)
    (J : simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶ ArrowsOver e)
    (hJ : J ≫ toArrow e = overcategoryArrow (SSet.const z))
    (hJ' : J ≫ toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    ∃ J' : simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶
        correspondenceFiber (toInterval e) i,
      J' ≫ pullback.fst _ _ = J ∧ SimplicialMap.IsFullyFaithful J' := by
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm e.edge = SSet.const z := by
    rw [SSet.const_comp, hz]
  have pb : IsPullback (pullback.fst (toInterval e)
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ toArrow e)
      (pullback.snd _ _) (arrowEndpoint C 1) (SSet.const z) := by
    rw [← hc]
    exact ((IsPullback.of_hasPullback (toInterval e) _).flip.paste_vert
      (IsPullback.of_hasPullback (arrowEndpoint C 1) (SSet.yonedaEquiv.symm e.edge)).flip).flip
  let J' : simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      correspondenceFiber (toInterval e) i :=
    pullback.lift J (stdSimplex.isTerminalObj₀.from _) (by rw [hJ', SSet.comp_const])
  have hJ₁ : J' ≫ pullback.fst _ _ = J := pullback.lift_fst _ _ _
  refine ⟨J', hJ₁, isFullyFaithful_of_categoricalEquivalences ?_⟩
  have h : J' = overcategoryToFixedTargetArrowFiber (SSet.const z) ≫ pb.isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, pb.isoPullback_hom_fst, ← Category.assoc, hJ₁, hJ]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
    (categoricalEquivalences.of_isIso _)

/-- **Composition with a coCartesian morphism.** Let `K` be a coCartesian morphism over `e` from
`u` to `v`. Composition with `K` is a bijection from the morphisms `v ⟶ w` of the slice over `z₁`
to the morphisms `u ⟶ w` over `e`, in the homotopy categories. -/
theorem bijective_homMk_comp_ofTarget [C.Quasicategory]
    {u : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (K : Edge ((ofSource e).app (op ⦋0⦌) u) ((ofTarget e).app (op ⦋0⦌) v))
    (hK : IsCocartesianEdge (toInterval e) (SSet.yonedaEquiv.symm K.edge))
    (w : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Function.Bijective fun ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w ↦
      homMk K ≫ homotopyCategoryMap (ofTarget e) ψ := by
  obtain ⟨J₀, h₀, -⟩ := categoricalEquivalences_lift (e := e) 0 (SlicePullback.edge_app_zero _)
    (ofSource e) (ofSource_toArrow e) (ofSource_toInterval e)
  obtain ⟨J₁, h₁, hJ₁⟩ := categoricalEquivalences_lift (e := e) 1 (SlicePullback.edge_app_one _)
    (ofTarget e) (ofTarget_toArrow e) (ofTarget_toInterval e)
  obtain ⟨ff⟩ := hJ₁.ordinary
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have : InnerFibration (toInterval e) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) ((innerFibration_iff _).1 this))
  have key : ∀ (S : simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C) ⟶ ArrowsOver e)
      (T : simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C) ⟶ ArrowsOver e)
      (_ : J₀ ≫ pullback.fst _ _ = S) (_ : J₁ ≫ pullback.fst _ _ = T)
      (K : Edge (S.app (op ⦋0⦌) u) (T.app (op ⦋0⦌) v))
      (_ : IsCocartesianEdge (toInterval e) (SSet.yonedaEquiv.symm K.edge)),
      Function.Bijective fun ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w ↦
        homMk K ≫ homotopyCategoryMap T ψ := by
    rintro _ _ rfl rfl K hK
    have h := (bijective_precomp_cocartesianEdge (toInterval e) (x := J₀.app _ u)
      (y := J₁.app _ v) K hK (J₁.app _ w)).comp
      (f := fun ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w ↦
        ((mapHomotopyCategory J₁).map ψ : HomotopyCategory.mk (J₁.app (op ⦋0⦌) v) ⟶
          HomotopyCategory.mk (J₁.app (op ⦋0⦌) w)))
        (ff.map_bijective (HomotopyCategory.mk v) (HomotopyCategory.mk w))
    refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mp h
    obtain ⟨ψ, rfl⟩ := HigherToposTheory.SliceClassification.exists_homMk_eq ψ
    rfl
  exact key _ _ h₀ h₁ K hK

/-- The slice over `z₀` is a full subcategory of the arrows over `e`, on homotopy categories. -/
theorem bijective_map_ofSource [C.Quasicategory]
    (u v : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Function.Bijective (homotopyCategoryMap (ofSource e) (a := u) (b := v)) := by
  obtain ⟨J₀, h₀, hJ₀⟩ := categoricalEquivalences_lift (e := e) 0 (SlicePullback.edge_app_zero _)
    (ofSource e) (ofSource_toArrow e) (ofSource_toInterval e)
  have := hJ₀.comp (isFullyFaithful_correspondenceFiber_fst (toInterval e) 0)
  rw [h₀] at this
  obtain ⟨ff⟩ := this.ordinary
  exact ff.map_bijective _ _

end ArrowsOver

end

end HigherToposTheory
