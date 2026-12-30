module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.SmallFilteredPosets
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Boundedness of compact objects, subobjects, and filtered subdiagram decomposition

Cardinality estimates and filtered-subdiagram decomposition for a `κ`-accessible
quasicategory `X : SSet.{u + 1}` (`IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ`),
supporting [HTT Lemma 6.4.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
and [HTT Proposition 5.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444):

* Every `κ`-compact object is a retract of a generator (`exists_retract_of_compact_generator`).
* Hom-sets out of generators in `hX` are `u`-small (`small_hom_from_generator`).
* Up to equivalence in `hX`, there is a `u`-small set of `κ`-compact objects
  (`small_compactIsoClasses`) and, for every `x : X _⦋0⦌`, a `u`-small set of subobjects
  (`small_subobjectIsoClasses`).
* Every object of `X` is `lam`-compact for some regular cardinal `lam : Cardinal.{u}`
  (`IsKappaAccessibleQuasicategory.exists_compact_rank`).
* For any regular cardinal `τ : Cardinal.{u}` with `HasSharpCardinalBound κ τ`, every
  object `x` is the apex of a `u`-small `τ`-filtered poset colimit whose stage values are
  colimits of `τ`-small `κ`-filtered poset diagrams in the generating subcategory `B`
  (`exists_subdiagram_decomposition`); in particular, every `τ`-compact object is a
  retract of one such `τ`-small `κ`-filtered stage colimit
  (`exists_retract_of_smallSubdiagramColimit`).
* For every regular cardinal `τ`, a `τ`-compact object that is the colimit of a `u`-small diagram
  is a retract of the colimit over a `τ`-small subcomplex
  (`exists_retract_of_smallSubcomplexColimit`).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Cone-leg edge helpers -/

section ConeLegHelpers

set_option backward.isDefEq.respectTransparency false in
/-- The leg edge of a right cone `c : K▷ ⟶ X` from the base vertex `(d ≫ c)(k)` to the
cone point `y`. -/
private def coneLegEdge {K X : SSet.{u}} (c : simplicialRightCone K ⟶ X) {y : X _⦋0⦌}
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const y) (k : K _⦋0⦌) :
    X.Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) y :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ c))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
      have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have h2 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialRightConeFunctor.map (SSet.const k) =
          SSet.const k ≫ simplicialRightConeDiagram.app K :=
        (simplicialRightConeDiagram.naturality (SSet.const k)).symm
      have h12 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ c) =
          (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ c := by
        rw [← Category.assoc, h1, ← Category.assoc _ _ c, h2, Category.assoc]
      rw [h12, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
      have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialRightConeFunctor.map (SSet.const k) =
          simplicialRightConePoint.app K :=
        (simplicialJoinInr_naturality (SSet.const k) (𝟙 (Δ[0] : SSet.{u}))).trans
          (Category.id_comp _)
      have h12 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (SSet.const k) ≫ c) =
          SSet.const y := by
        rw [← Category.assoc, h1, ← Category.assoc _ _ c, h2, hy]
      rw [h12, SSet.yonedaEquiv_const])

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism in `hX` from a `κ`-compact object `x` into the apex `y` of a small
`κ`-filtered colimit cone `c : K▷ ⟶ X` factors through some cone leg `coneLegEdge c hy k`. -/
private theorem exists_factor_along_filteredConeLeg {K X : SSet.{u + 1}} [X.Quasicategory]
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}} (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c) {y : X _⦋0⦌}
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const y)
    {x : X _⦋0⦌} (hx : IsKappaCompactObject.{u + 1, u, u} κ x)
    (m : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ (k : K _⦋0⦌) (s : SSet.HomotopyCategory.mk x ⟶
        SSet.HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)),
      s ≫ SSet.HomotopyCategory.homMk (coneLegEdge c hy k) = m := by
  obtain ⟨g₀, hg₀⟩ := exists_edge_of_homotopyCategory_hom m
  let g : X.Edge x y := g₀.ofEq rfl rfl
  have hg : SSet.HomotopyCategory.homMk g = m := hg₀
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hK c hc hy g
  have hd12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  have hd02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  let sEdge : X.Edge x ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd12, Category.assoc, h₁,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact g.src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd02, Category.assoc, h₀,
          stdSimplex.yonedaEquiv_δ_comp]
        exact (coneLegEdge c hy k).src_eq)
  have hComp : Edge.CompStruct sEdge (coneLegEdge c hy k) g :=
    ⟨SSet.yonedaEquiv T,
      by change X.δ (2 : Fin 3) (SSet.yonedaEquiv T) = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl,
      by change X.δ (0 : Fin 3) (SSet.yonedaEquiv T) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]; rfl,
      by change X.δ (1 : Fin 3) (SSet.yonedaEquiv T) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h₁,
        Equiv.apply_symm_apply]; rfl⟩
  exact ⟨k, SSet.HomotopyCategory.homMk sEdge,
    (SSet.HomotopyCategory.homMk_comp_homMk hComp).trans hg⟩

end ConeLegHelpers

/-! ### Retracts, small hom-sets, and smallness of compact isomorphism classes -/

section CompactBoundedness

/-- In `hX`, any two retracts of the same object with the same splitting idempotent are
isomorphic. -/
private theorem iso_of_retract_eq_idempotent {C : Type*} [Category C] {b x y : C}
    (rx : Retract x b) (ry : Retract y b) (h : rx.r ≫ rx.i = ry.r ≫ ry.i) :
    Nonempty (x ≅ y) :=
  ⟨{ hom := rx.i ≫ ry.r
     inv := ry.i ≫ rx.r
     hom_inv_id := by
       rw [Category.assoc, ← Category.assoc ry.r ry.i rx.r, ← h, Category.assoc,
         rx.retract_assoc, rx.retract]
     inv_hom_id := by
       rw [Category.assoc, ← Category.assoc rx.r rx.i ry.r, h, Category.assoc,
         ry.retract_assoc, ry.retract] }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every `κ`-compact object of a `κ`-accessible quasicategory is a retract in `hX` of
some object in the generating small full subcategory `B`. -/
theorem exists_retract_of_compact_generator {X B : SSet.{u + 1}} [X.Quasicategory]
    {κ : Cardinal.{u}} (f : B ⟶ X)
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    {x : X _⦋0⦌} (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
    ∃ b : B _⦋0⦌, Nonempty (Retract (SSet.HomotopyCategory.mk x)
      (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b))) := by
  obtain ⟨K, _, hK, d, c, hcd, hc, ⟨e⟩⟩ := hGen x
  let y := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨k, s, hs⟩ := exists_factor_along_filteredConeLeg hK c hc hy hx e.inv
  have hv : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
      f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
    rw [hcd]; rfl
  refine ⟨d.app (op ⦋0⦌) k, ⟨{
    i := s ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hv)
    r := eqToHom (congrArg SSet.HomotopyCategory.mk hv.symm) ≫
      SSet.HomotopyCategory.homMk (coneLegEdge c hy k) ≫ e.hom
    retract := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc s, hs, e.inv_hom_id] }⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a `κ`-accessible quasicategory, hom-sets in `hX` out of any generating object `f(b)`
are `u`-small. -/
theorem small_hom_from_generator {X B : SSet.{u + 1}} [X.Quasicategory] [B.Quasicategory]
    [FunctorToTypes.Small.{u} B] {κ : Cardinal.{u}} (f : B ⟶ X)
    (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    (b : B _⦋0⦌) (x : X _⦋0⦌) :
    Small.{u} (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ SSet.HomotopyCategory.mk x) := by
  obtain ⟨K, hSmallK, hK, d, c, hcd, hc, ⟨e⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  let y := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  have hv (k : K _⦋0⦌) :
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k = f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
    rw [hcd]; rfl
  obtain ⟨ff⟩ := hf.ordinary
  let : (SSet.mapHomotopyCategory f).Full := ff.full
  let : Small.{u} (K _⦋0⦌) := hSmallK (op ⦋0⦌)
  let : ∀ k : K _⦋0⦌,
      Small.{u} (SSet.HomotopyCategory.mk b ⟶ SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k)) := by
    intro k
    have : Small.{u} (B.Edge b (d.app (op ⦋0⦌) k)) :=
      small_of_injective (f := fun e : B.Edge b (d.app (op ⦋0⦌) k) ↦ e.edge)
        (fun _ _ h ↦ Edge.ext h)
    exact small_of_surjective (f := fun e : B.Edge b (d.app (op ⦋0⦌) k) ↦
      SSet.HomotopyCategory.homMk e) (fun m ↦ by
        obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom m
        exact ⟨e.ofEq rfl rfl, he⟩)
  refine small_of_surjective
    (f := fun p : (Σ k : K _⦋0⦌,
        SSet.HomotopyCategory.mk b ⟶ SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k)) ↦
      (SSet.mapHomotopyCategory f).map p.2 ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (hv p.1).symm) ≫
        SSet.HomotopyCategory.homMk (coneLegEdge c hy p.1) ≫ e.hom) ?_
  intro m
  obtain ⟨k, s, hs⟩ := exists_factor_along_filteredConeLeg hK c hc hy (hComp b) (m ≫ e.inv)
  let u : (SSet.mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk b) ⟶
      (SSet.mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k)) :=
    s ≫ eqToHom (congrArg SSet.HomotopyCategory.mk (hv k))
  obtain ⟨u₀, hu₀⟩ := (SSet.mapHomotopyCategory f).map_surjective u
  refine ⟨⟨k, u₀⟩, ?_⟩
  dsimp only
  rw [hu₀]
  dsimp only [u]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc s, hs, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Equivalence classes of `κ`-compact objects of `X` in `hX` form a `u`-small type. -/
theorem small_compactIsoClasses {X : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) :
    ∃ (I : Type u) (rep : I → X _⦋0⦌),
      (∀ i, IsKappaCompactObject.{u + 1, u, u} κ (rep i)) ∧
      ∀ x : X _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ x →
        ∃ i, Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk (rep i)) := by
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc
  let : X.Quasicategory := hCol.quasicategory
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
  let : ∀ b : B _⦋0⦌, Small.{u} (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b)) := fun b ↦
    small_hom_from_generator f hf hComp hGen b (f.app (op ⦋0⦌) b)
  let IdemIdx := Σ b : B _⦋0⦌,
    (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b))
  let : Small.{u} IdemIdx := inferInstance
  let Realized : Set IdemIdx :=
    { p | ∃ (x : X _⦋0⦌) (_ : IsKappaCompactObject.{u + 1, u, u} κ x)
        (r : Retract (SSet.HomotopyCategory.mk x) (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) p.1))),
        r.r ≫ r.i = p.2 }
  let : Small.{u} Realized := small_of_injective Subtype.val_injective
  let e : Realized ≃ Shrink.{u} Realized := equivShrink Realized
  refine ⟨Shrink.{u} Realized, fun i ↦ (e.symm i).property.choose,
    fun i ↦ (e.symm i).property.choose_spec.choose, fun x hx ↦ ?_⟩
  obtain ⟨b, ⟨rx⟩⟩ := exists_retract_of_compact_generator f hGen hx
  let p : Realized := ⟨⟨b, rx.r ≫ rx.i⟩, ⟨x, hx, rx, rfl⟩⟩
  refine ⟨e p, ?_⟩
  have hp : e.symm (e p) = p := e.symm_apply_apply p
  obtain ⟨ry, hry⟩ := (e.symm (e p)).property.choose_spec.choose_spec
  have h1 : (e.symm (e p)).1.1 = b := congrArg (fun q : Realized ↦ q.1.1) hp
  let ry' : Retract (SSet.HomotopyCategory.mk (e.symm (e p)).property.choose)
      (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b)) :=
    { i := ry.i ≫ eqToHom (congrArg (fun b' ↦ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b')) h1)
      r := eqToHom (congrArg (fun b' ↦ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b')) h1.symm) ≫ ry.r
      retract := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ry.retract] }
  have hEq : rx.r ≫ rx.i = ry'.r ≫ ry'.i := by
    have hIdem : ∀ (q : Realized) (hq : q = p)
        (r : Retract (SSet.HomotopyCategory.mk q.property.choose)
          (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) q.1.1))),
        r.r ≫ r.i = q.1.2 →
        rx.r ≫ rx.i =
          eqToHom (congrArg (fun b' ↦ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b'))
            (congrArg (fun q : Realized ↦ q.1.1) hq).symm) ≫
            r.r ≫ r.i ≫
          eqToHom (congrArg (fun b' ↦ SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b'))
            (congrArg (fun q : Realized ↦ q.1.1) hq)) := by
      rintro q rfl r hr
      simp [hr, p]
    simpa [ry', Category.assoc] using hIdem (e.symm (e p)) hp ry hry
  exact iso_of_retract_eq_idempotent rx ry' hEq

end CompactBoundedness

/-! ### Boundedness of subobjects of any object in a κ-accessible quasicategory -/

section SubobjectBoundedness

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty `(-1)`-truncated Kan complex has trivial Kan fibration to the terminal object. -/
private theorem trivialKanFibrations_terminal_of_isHomotopyTruncated_neg_one
    {Z : SSet.{u}} [Z.KanComplex] (hZ : IsHomotopyTruncated (-1) Z) (hne : Nonempty (Z _⦋0⦌)) :
    trivialKanFibrations (terminal.from Z) := by
  rw [trivialKanFibrations_iff]
  intro m
  cases m with
  | zero =>
    refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
    let z₀ : Z _⦋0⦌ := Classical.choice hne
    refine ⟨SSet.const z₀, ?_, terminal.hom_ext _ _⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim (x.property (fun y ↦ ⟨0, Fin.ext (by omega)⟩))
  | succ r =>
    let e := terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{u})
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hZ0 : IsHomotopyTruncated (-1) (Δ[0] : SSet.{u}) :=
      ((isHomotopyTruncated_neg_two_iff (X := (Δ[0] : SSet.{u}))).2
        ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (by
          have heq : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [heq]; infer_instance))).mono (by decide)
    have hF : HomotopicalAlgebra.Fibration (stdSimplex.isTerminalObj₀.from Z) := by
      have hcomp : terminal.from Z ≫ e.hom = stdSimplex.isTerminalObj₀.from Z :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hcomp]
      infer_instance
    have hL : HasLiftingProperty (SSet.boundary (r + 1)).ι (stdSimplex.isTerminalObj₀.from Z) :=
      hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated
        (stdSimplex.isTerminalObj₀.from Z) hZ hZ0 (r + 1) (by omega)
    have hcomp : terminal.from Z = stdSimplex.isTerminalObj₀.from Z ≫ e.inv :=
      terminal.hom_ext _ _
    rw [hcomp]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- If a morphism `g : a → x` factors in `hX` through `j : v → x`, then there is an edge
`overcategoryVertex g ⟶ overcategoryVertex j` in the slice `X_{/x}`. -/
private theorem exists_overcategory_edge_of_factor {X : SSet.{u}} [X.Quasicategory]
    {a v x : X _⦋0⦌} (g : X.Edge a x) (j : X.Edge v x)
    (h : ∃ u : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk v,
      u ≫ SSet.HomotopyCategory.homMk j = SSet.HomotopyCategory.homMk g) :
    Nonempty ((simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Edge
      (overcategoryVertex g) (overcategoryVertex j)) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨e₀, he₀⟩ := exists_edge_of_homotopyCategory_hom u
  let e : X.Edge a v := e₀.ofEq rfl rfl
  have hcomp : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk j =
      SSet.HomotopyCategory.homMk g := by
    change SSet.HomotopyCategory.homMk e₀ ≫ SSet.HomotopyCategory.homMk j = _
    rw [he₀, hu]
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let σ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm t.simplex
  have hInr : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  let m : (Δ[1] : SSet.{u}) ⟶ D :=
    (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})).symm
      ⟨(simplicialJoinStdIso 1 0).hom ≫ σ, by
        rw [← Category.assoc, hInr, Category.assoc]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        have hd0 : X.δ (0 : Fin 3) t.simplex = j.edge := t.d₀
        rw [hd0]
        exact j.tgt_eq⟩
  have hJoinNat (i : Fin 2) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (Fin.castSucc i) := by
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map _ = _
    congr 2
    ext k; fin_cases i <;> fin_cases k <;> rfl
  have hOverVal : ∀ {b : X _⦋0⦌} (e' : X.Edge b x),
      ((simplicialOvercategoryVertexEquiv (SSet.const x)) (overcategoryVertex e')).val =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e'.edge := by
    intro b e'
    have h1 := congrArg SSet.yonedaEquiv.symm (overVertexEdgeStruct_overcategoryVertex_edge e')
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x (overcategoryVertex e'))) = _ at h1
    rw [Equiv.symm_apply_apply] at h1
    dsimp only [overVertexEdge] at h1
    exact (Iso.inv_comp_eq (simplicialJoinStdIso 0 0)).1 h1
  refine ⟨Edge.mk (SSet.yonedaEquiv m)
    (by
      apply (simplicialOvercategoryVertexEquiv (SSet.const x)).injective
      apply Subtype.ext
      rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.symm_apply_apply]
      have hnat := simplicialOvercategoryHomEquiv_naturality (SSet.const x)
        (stdSimplex.δ (1 : Fin 2)) m
      rw [hnat]
      dsimp only [m]
      rw [Equiv.apply_symm_apply, hOverVal g, ← Category.assoc, hJoinNat 1, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact t.d₁)
    (by
      apply (simplicialOvercategoryVertexEquiv (SSet.const x)).injective
      apply Subtype.ext
      rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.symm_apply_apply]
      have hnat := simplicialOvercategoryHomEquiv_naturality (SSet.const x)
        (stdSimplex.δ (0 : Fin 2)) m
      rw [hnat]
      dsimp only [m]
      rw [Equiv.apply_symm_apply, hOverVal j, ← Category.assoc, hJoinNat 0, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact t.d₀)⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a `κ`-accessible quasicategory, if `i : u → x` and `j : v → x` are monomorphisms
through which the exact same morphisms from generating objects `f(b)` factor, then `u ≅ v`
in `hX`. -/
private theorem iso_of_same_generator_factorizations {X B : SSet.{u + 1}} [X.Quasicategory]
    {κ : Cardinal.{u}} (f : B ⟶ X)
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    {x u v : X _⦋0⦌} (i : X.Edge u x) (j : X.Edge v x)
    (hi : IsMonomorphism i) (hj : IsMonomorphism j)
    (hSame : ∀ (b : B _⦋0⦌) (g : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶
        SSet.HomotopyCategory.mk x),
      (∃ h : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ SSet.HomotopyCategory.mk u,
        h ≫ SSet.HomotopyCategory.homMk i = g) ↔
      (∃ h : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ SSet.HomotopyCategory.mk v,
        h ≫ SSet.HomotopyCategory.homMk j = g)) :
    Nonempty (SSet.HomotopyCategory.mk u ≅ SSet.HomotopyCategory.mk v) := by
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have liftMap : ∀ {a w : X _⦋0⦌} (α : X.Edge a x) (β : X.Edge w x),
      IsMonomorphism β →
      (∀ (b : B _⦋0⦌) (g : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶
          SSet.HomotopyCategory.mk x),
        (∃ h, h ≫ SSet.HomotopyCategory.homMk α = g) →
        (∃ h, h ≫ SSet.HomotopyCategory.homMk β = g)) →
      Nonempty (SSet.HomotopyCategory.mk (overcategoryVertex α) ⟶
        SSet.HomotopyCategory.mk (overcategoryVertex β)) := by
    intro a w α β hβ hFact
    obtain ⟨K, _, _, d, c, hcd, hc, ⟨e⟩⟩ := hGen a
    obtain ⟨α'₀, hα'₀⟩ := exists_edge_of_homotopyCategory_hom (e.hom ≫ SSet.HomotopyCategory.homMk α)
    let α' : X.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) x := α'₀.ofEq rfl rfl
    have hα' : SSet.HomotopyCategory.homMk α' = e.hom ≫ SSet.HomotopyCategory.homMk α := hα'₀
    have : HasLiftingProperty (simplicialJoinInr K (Δ[0] : SSet.{u + 1})) π :=
      isRightAnodyne_simplicialRightConePoint K π hπ
    have hApexC : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c =
        SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    have sq : CommSq (SSet.const (overcategoryVertex α'))
        (simplicialJoinInr K (Δ[0] : SSet.{u + 1})) π c :=
      ⟨by rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex, hApexC]⟩
    let c' : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ D := sq.lift
    have hc'π : c' ≫ π = c := sq.fac_right
    have hc'v : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c' = SSet.const (overcategoryVertex α') :=
      sq.fac_left
    have hc' : IsColimitDiagram c' := by
      refine (isColimitDiagram_iff_isColimitDiagram_comp_projection _ c' ?_).2 (hc'π.symm ▸ hc)
      have h (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) (hq : c = q) :
          ∃ c₀, IsInfinityColimit (simplicialJoinInl K Δ[0] ≫ q) c₀ := by
        subst hq
        exact ⟨_, hc⟩
      exact h _ hc'π.symm
    let p : K ⟶ D := simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ c'
    let vβ : D _⦋0⦌ := overcategoryVertex β
    have hvβ : IsTruncatedObject (-1) vβ :=
      (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) β).1 hβ
    let W := simplicialOvercategoryProjection (SSet.const vβ : (Δ[0] : SSet.{u + 1}) ⟶ D)
    have hW : (monomorphisms SSet.{u + 1}).rlp (pullback.snd W p) := by
      refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _
        (MorphismProperty.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))) fun k ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k' : K _⦋0⦌, SSet.const k' = k :=
        ⟨SSet.yonedaEquiv k, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
      let pk : D _⦋0⦌ := p.app (op ⦋0⦌) k
      let hpk_edge := overVertexEdgeStruct x pk
      have hpk_eq : overcategoryVertex hpk_edge = pk := overcategoryVertex_overVertexEdgeStruct x pk
      have hne : Nonempty ((HigherToposTheory.rightMappingSpace pk vβ) _⦋0⦌) := by
        rw [← hpk_eq]
        let legD : D.Edge pk (overcategoryVertex α') := coneLegEdge c' hc'v k
        have hleg := overEdge_comp_homMk x legD
        have hα'_edge : (overVertexEdgeStruct x (overcategoryVertex α')).edge = α'.edge :=
          overVertexEdgeStruct_overcategoryVertex_edge α'
        have hα'_src : π.app (op ⦋0⦌) (overcategoryVertex α') =
            c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
          simplicialOvercategoryProjection_overcategoryVertex α'
        let m : SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) pk) ⟶
            SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) :=
          SSet.HomotopyCategory.homMk (legD.map π) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hα'_src)
        have hm : m ≫ SSet.HomotopyCategory.homMk α' = SSet.HomotopyCategory.homMk hpk_edge := by
          dsimp only [m]
          rw [Category.assoc]
          have h1 : eqToHom (congrArg SSet.HomotopyCategory.mk hα'_src) ≫
              SSet.HomotopyCategory.homMk α' =
              SSet.HomotopyCategory.homMk (overVertexEdgeStruct x (overcategoryVertex α')) := by
            have hAux : ∀ {a₁ a₂ : X _⦋0⦌} (h : a₁ = a₂) (e₁ : X.Edge a₁ x) (e₂ : X.Edge a₂ x),
                e₁.edge = e₂.edge →
                eqToHom (congrArg SSet.HomotopyCategory.mk h) ≫ SSet.HomotopyCategory.homMk e₂ =
                  SSet.HomotopyCategory.homMk e₁ := by
              rintro a _ rfl e₁ e₂ he
              simp only [eqToHom_refl, Category.id_comp]
              exact congrArg SSet.HomotopyCategory.homMk (Edge.ext he.symm)
            exact hAux hα'_src (overVertexEdgeStruct x (overcategoryVertex α')) α' hα'_edge
          rw [h1]
          exact hleg
        have hsrc : π.app (op ⦋0⦌) pk = f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
          have : (p ≫ π).app (op ⦋0⦌) k = (d ≫ f).app (op ⦋0⦌) k := by
            dsimp only [p]
            rw [Category.assoc, hc'π]
            exact congrArg (fun g : K ⟶ X ↦ g.app (op ⦋0⦌) k) hcd
          exact this
        let gB : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k)) ⟶
            SSet.HomotopyCategory.mk x :=
          eqToHom (congrArg SSet.HomotopyCategory.mk hsrc.symm) ≫
            SSet.HomotopyCategory.homMk hpk_edge
        have hFactB : ∃ h, h ≫ SSet.HomotopyCategory.homMk β = gB := by
          apply hFact (d.app (op ⦋0⦌) k) gB
          refine ⟨eqToHom (congrArg SSet.HomotopyCategory.mk hsrc.symm) ≫ m ≫ e.hom, ?_⟩
          rw [Category.assoc, Category.assoc, ← hα', hm]
        obtain ⟨hB, hhB⟩ := hFactB
        obtain ⟨eOver⟩ := exists_overcategory_edge_of_factor hpk_edge β
          ⟨eqToHom (congrArg SSet.HomotopyCategory.mk hsrc) ≫ hB, by
            rw [Category.assoc, hhB]
            dsimp only [gB]
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]⟩
        exact ⟨SSet.yonedaEquiv (pullback.lift
          (SSet.const (overcategoryVertex eOver)) (𝟙 (Δ[0] : SSet.{u + 1}))
          (by rw [Category.id_comp, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]))⟩
      have : (HigherToposTheory.rightMappingSpace pk vβ).KanComplex :=
        rightMappingSpace_kanComplex pk vβ
      have hTriv : trivialKanFibrations (terminal.from
          (HigherToposTheory.rightMappingSpace pk vβ)) :=
        trivialKanFibrations_terminal_of_isHomotopyTruncated_neg_one (hvβ pk) hne
      rw [SSet.rlp_monomorphisms]
      let iso : pullback (pullback.snd W p) (SSet.const k) ≅
          HigherToposTheory.rightMappingSpace pk vβ :=
        pullbackLeftPullbackSndIso W p (SSet.const k) ≪≫
          eqToIso (congrArg (fun t ↦ pullback W t) (SSet.const_comp k p))
      exact (trivialKanFibrations.arrow_mk_iso_iff
        (Arrow.isoMk iso (Iso.refl _) (terminal.hom_ext _ _))).2 hTriv
    obtain ⟨σ, _, hσ, -⟩ := exists_coherentSection_of_rlp_monomorphisms hW
    let F := simplicialOvercategoryHomEquiv (SSet.const vβ : (Δ[0] : SSet.{u + 1}) ⟶ D) K
      (σ ≫ pullback.fst W p)
    have hF : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ F.val = p := by
      rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
        ← Category.assoc, hσ, Category.id_comp]
    obtain ⟨eF, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hc'
      ((simplicialUndercategoryVertexEquiv _).symm ⟨F.val, hF⟩)
    have hproj (q : { q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ D //
          simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ q = p }) {z : D _⦋0⦌}
        (hz : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q.val = SSet.const z) :
        (simplicialUndercategoryProjection p).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv p).symm q) = z := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, hz,
        SSet.yonedaEquiv_symm_zero]
    let kEdge := ((Edge.mk eF he₁ he₀).map (simplicialUndercategoryProjection p)).ofEq
      (hproj ⟨c', rfl⟩ hc'v) (hproj ⟨F.val, hF⟩ F.property)
    obtain ⟨edgeInv⟩ := exists_overcategory_edge_of_factor α α'
      ⟨e.inv, by rw [hα', ← Category.assoc, e.inv_hom_id, Category.id_comp]⟩
    exact ⟨SSet.HomotopyCategory.homMk edgeInv ≫ SSet.HomotopyCategory.homMk kEdge⟩
  obtain ⟨m₁⟩ := liftMap i j hj (fun b g ↦ (hSame b g).1)
  obtain ⟨m₂⟩ := liftMap j i hi (fun b g ↦ (hSame b g).2)
  have hiT : IsTruncatedObject (-1) (overcategoryVertex i) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) i).1 hi
  have hjT : IsTruncatedObject (-1) (overcategoryVertex j) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) j).1 hj
  have hSub (z w : D _⦋0⦌) (hw : IsTruncatedObject (-1) w) :
      Subsingleton (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk w) :=
    subterminalHom_subsingleton hw z
  let : Subsingleton (SSet.HomotopyCategory.mk (overcategoryVertex i) ⟶
      SSet.HomotopyCategory.mk (overcategoryVertex i)) := hSub _ _ hiT
  let : Subsingleton (SSet.HomotopyCategory.mk (overcategoryVertex j) ⟶
      SSet.HomotopyCategory.mk (overcategoryVertex j)) := hSub _ _ hjT
  let isoD : SSet.HomotopyCategory.mk (overcategoryVertex i) ≅
      SSet.HomotopyCategory.mk (overcategoryVertex j) :=
    { hom := m₁, inv := m₂, hom_inv_id := Subsingleton.elim _ _, inv_hom_id := Subsingleton.elim _ _ }
  have hIsoX := (SSet.mapHomotopyCategory π).mapIso isoD
  refine ⟨eqToIso ?_ ≪≫ hIsoX ≪≫ eqToIso ?_⟩
  · change _ = SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) (overcategoryVertex i))
    rw [simplicialOvercategoryProjection_overcategoryVertex]
  · change SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) (overcategoryVertex j)) = _
    rw [simplicialOvercategoryProjection_overcategoryVertex]

/-- For every object `x` of a `κ`-accessible quasicategory `X`, the isomorphism classes of
subobjects of `x` (objects `u` admitting a monomorphism `u → x`) form a `u`-small type. -/
theorem small_subobjectIsoClasses {X : SSet.{u + 1}} [X.Quasicategory] {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) (x : X _⦋0⦌) :
    ∃ (I : Type u) (rep : I → X _⦋0⦌),
      (∀ i, ∃ m : X.Edge (rep i) x, IsMonomorphism m) ∧
      ∀ (u : X _⦋0⦌) (m : X.Edge u x), IsMonomorphism m →
        ∃ i, Nonempty (SSet.HomotopyCategory.mk u ≅ SSet.HomotopyCategory.mk (rep i)) := by
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
  let : ∀ b : B _⦋0⦌, Small.{u} (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶
      SSet.HomotopyCategory.mk x) := fun b ↦ small_hom_from_generator f hf hComp hGen b x
  let Probe := Σ b : B _⦋0⦌,
    (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ SSet.HomotopyCategory.mk x)
  let : Small.{u} Probe := inferInstance
  let : Small.{u} (Set Probe) :=
    small_of_injective (f := fun S : Set Probe ↦ (equivShrink.{u} Probe).symm ⁻¹' S)
      (fun S T h ↦ by
        ext p
        have := Set.ext_iff.mp h (equivShrink.{u} Probe p)
        simpa using this)
  let SieveOf {u : X _⦋0⦌} (m : X.Edge u x) : Set Probe :=
    { p | ∃ h : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) p.1) ⟶ SSet.HomotopyCategory.mk u,
        h ≫ SSet.HomotopyCategory.homMk m = p.2 }
  let Realized : Set (Set Probe) :=
    { S | ∃ (u : X _⦋0⦌) (m : X.Edge u x), IsMonomorphism m ∧ SieveOf m = S }
  let : Small.{u} Realized := small_of_injective Subtype.val_injective
  let e : Realized ≃ Shrink.{u} Realized := equivShrink Realized
  refine ⟨Shrink.{u} Realized, fun idx ↦ (e.symm idx).property.choose,
    fun idx ↦ let ⟨m, hm, _⟩ := (e.symm idx).property.choose_spec; ⟨m, hm⟩,
    fun u m hm ↦ ?_⟩
  let S : Realized := ⟨SieveOf m, ⟨u, m, hm, rfl⟩⟩
  refine ⟨e S, ?_⟩
  have hS : e.symm (e S) = S := e.symm_apply_apply S
  obtain ⟨m', hm', hEq⟩ := (e.symm (e S)).property.choose_spec
  refine iso_of_same_generator_factorizations f hGen m m' hm hm' fun b g ↦ ?_
  have hmem : (⟨b, g⟩ : Probe) ∈ SieveOf m ↔ (⟨b, g⟩ : Probe) ∈ SieveOf m' := by
    rw [hEq]
    change (⟨b, g⟩ : Probe) ∈ S.1 ↔ (⟨b, g⟩ : Probe) ∈ (e.symm (e S)).1
    rw [hS]
  exact hmem

end SubobjectBoundedness

/-! ### Every object is lam-compact for some small regular cardinal lam -/

section ExistsCompactRank

/-- Every object of a `κ`-accessible quasicategory `X` is `lam`-compact for some regular
cardinal `lam : Cardinal.{u}` with `κ ≤ lam`. -/
theorem IsKappaAccessibleQuasicategory.exists_compact_rank {X : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) (x : X _⦋0⦌) :
    ∃ lam : Cardinal.{u}, lam.IsRegular ∧ κ ≤ lam ∧ IsKappaCompactObject.{u + 1, u, u} lam x := by
  obtain ⟨hCol, B, _, _, f, _, hComp, hGen⟩ := hAcc
  let : X.Quasicategory := hCol.quasicategory
  obtain ⟨K, hSmallK, _, d, c, hcd, hc, ⟨e⟩⟩ := hGen x
  have hSmallN : Small.{u} K.N := by
    have : Small.{u} (Σ n : ℕ, K _⦋n⦌) :=
      @small_sigma ℕ (fun n ↦ K _⦋n⦌) inferInstance (fun n ↦ hSmallK (op ⦋n⦌))
    refine small_of_injective (f := fun s : K.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) ?_
    intro s₁ s₂ h
    cases s₁ with | mk n₁ x₁ =>
    cases s₂ with | mk n₂ x₂ =>
    have hn : n₁ = n₂ := (Sigma.mk.inj_iff.mp h).1
    subst hn
    have hx : x₁.1 = x₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hsub : x₁ = x₂ := Subtype.ext hx
    subst hsub
    rfl
  let μ : Cardinal.{u} := max κ (Cardinal.mk (Shrink.{u} K.N))
  let lam : Cardinal.{u} := Order.succ μ
  have hμinf : Cardinal.aleph0 ≤ μ := hCol.isRegular.aleph0_le.trans (le_max_left _ _)
  have hlamReg : lam.IsRegular := Cardinal.isRegular_succ hμinf
  have hκlam : κ ≤ lam := (le_max_left _ _).trans (Order.le_succ μ)
  have hKN : HasCardinalLT K.N lam := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} K.N) lam, hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_right κ _).trans_lt (Order.lt_succ μ)
  have hApexComp : IsKappaCompactObject.{u + 1, u, u} lam (colimitConeApex c) :=
    IsKappaCompactObject.of_isColimitDiagram_smallCardinal (hCol.of_le hlamReg hκlam) hKN c hc
      fun k ↦ by
        have hv : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
            f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by rw [hcd]; rfl
        rw [hv]
        exact (hComp (d.app (op ⦋0⦌) k)).of_le hlamReg hκlam
  have hEqApex : colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
    rw [SSet.yonedaEquiv_comp]
    rfl
  exact ⟨lam, hlamReg, hκlam, (hEqApex ▸ hApexComp).of_iso e⟩

end ExistsCompactRank

/-! ### Filtered subdiagram decomposition (HTT Lemma 5.4.2.8 + Cor 4.2.3.10) -/

section SubdiagramDecomposition

open DiagramDecomposition

private def subposetNerveSubcomplex {A : Type u} [PartialOrder A] (S : Set A) :
    (nerve (ULift.{u + 1} A)).Subcomplex where
  obj d := { c | ∀ i : Fin (d.unop.len + 1), (c.obj i).down ∈ S }
  map f _ hc i := hc (f.unop.toOrderHom i)

private def subposetNerveIso {A : Type u} [PartialOrder A] (S : Set A) :
    nerve (ULift.{u + 1} S) ≅ (subposetNerveSubcomplex S).toSSet := by
  let incl : ULift.{u + 1} S ⥤ ULift.{u + 1} A :=
    { obj s := ULift.up s.down.1
      map f := homOfLE f.down.down }
  let g : nerve (ULift.{u + 1} S) ⟶ (subposetNerveSubcomplex S).toSSet :=
    Subcomplex.lift (nerveMap incl) (by
      rintro ⟨n⟩ _ ⟨c, rfl⟩ i
      exact (c.obj i).down.2)
  have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (g.app d) := by
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      constructor
      · intro c₁ c₂ h
        have hv := congrArg Subtype.val h
        refine ComposableArrows.ext (fun i ↦ ULift.ext (Subtype.ext ?_)) (by subsingleton)
        have hi := congrArg (fun c : ComposableArrows (ULift.{u + 1} A) n ↦ (c.obj i).down) hv
        exact hi
      · rintro ⟨c, hc⟩
        let c' : ComposableArrows (ULift.{u + 1} S) n :=
          ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up ⟨(c.obj i).down, hc i⟩)
            (fun i ↦ homOfLE (show ULift.up.{u + 1, u} (⟨(c.obj i.castSucc).down, hc i.castSucc⟩ : S) ≤
                ULift.up.{u + 1, u} (⟨(c.obj i.succ).down, hc i.succ⟩ : S) from
              leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)))
        refine ⟨c', Subtype.ext ?_⟩
        refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
        change ((c'.obj i).down).1 = (c.obj i).down
        rfl
  let : IsIso g := (NatTrans.isIso_iff_isIso_app g).2 fun d ↦ (isIso_iff_bijective (f := g.app d)).2 (hbij d)
  exact asIso g

private theorem isKappaFiltered_uliftPoset_iff {A : Type u} [PartialOrder A]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] :
    IsKappaFiltered (nerve (ULift.{u + 1} A)) κ ↔ IsCardinalFiltered A κ := by
  rw [isKappaFiltered_nerve_iff Fact.out]
  constructor
  · intro h
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range (fun j ↦ ULift.up.{u + 1} (F.obj j))) κ := by
      have hJ : HasCardinalLT J κ := hasCardinalLT_of_hasCardinalLT_arrow hF
      exact hJ.of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h _ hSet
    exact ⟨{ pt := b.down, ι.app j := homOfLE (show F.obj j ≤ b.down from hb _ ⟨j, rfl⟩) }⟩
  · intro h S hS
    let : IsCardinalFiltered A κ := h
    have hS' : HasCardinalLT (ULift.down '' S) κ :=
      hS.of_surjective (fun s : S ↦ (⟨s.1.down, s.1, s.2, rfl⟩ : ULift.down '' S))
        (by rintro ⟨a, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    let m := IsCardinalFiltered.max (Subtype.val : (ULift.down '' S) → A) hS'
    refine ⟨ULift.up m, fun a ha ↦ ?_⟩
    have hle : a.down ≤ m :=
      leOfHom (IsCardinalFiltered.toMax (Subtype.val : (ULift.down '' S) → A) hS'
        ⟨a.down, a, ha, rfl⟩)
    exact hle

private theorem small_nerve_uliftPoset (A : Type u) [PartialOrder A] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} A)) :=
  small_nerve_liftedPoset A

private theorem hasCardinalLT_nerve_uliftPoset {A : Type u} [PartialOrder A]
    {τ : Cardinal.{u}} (hτ : Cardinal.aleph0 ≤ τ) (hA : HasCardinalLT A τ) :
    HasCardinalLT (nerve (ULift.{u + 1} A)).N τ :=
  hasCardinalLT_nerve_of_partialOrder hτ (hA.of_injective ULift.down ULift.down_injective)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.4.2.8 + Cor 4.2.3.10 subdiagram decomposition.**
In a `κ`-accessible quasicategory `X` witnessed by `f : B ⟶ X`, for every regular cardinal
`τ : Cardinal.{u}` with `HasSharpCardinalBound κ τ` and every object `x : X _⦋0⦌`, there is a
`τ`-filtered poset `I : Type u` and a colimit cone `c : (nerve (ULift I))▷ ⟶ X` with apex `≅ x`
such that each stage value `c(i)` is the apex of a `τ`-small `κ`-filtered poset colimit factoring
through `f : B ⟶ X` (and in particular is `τ`-compact). -/
theorem exists_subdiagram_decomposition {X B : SSet.{u + 1}} [X.Quasicategory]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    (f : B ⟶ X) (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    (x : X _⦋0⦌) :
    ∃ (I : Type u) (_ : PartialOrder I)
      (_ : IsKappaFiltered (nerve (ULift.{u + 1} I)) τ)
      (c : simplicialRightCone (nerve (ULift.{u + 1} I)) ⟶ X),
      IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) ∧
      ∀ i : I,
        ∃ (P : Type u) (_ : PartialOrder P)
          (_ : HasCardinalLT P τ) (_ : IsKappaFiltered (nerve (ULift.{u + 1} P)) κ)
          (dP : nerve (ULift.{u + 1} P) ⟶ B) (cP : simplicialRightCone (nerve (ULift.{u + 1} P)) ⟶ X),
          simplicialRightConeDiagram.app _ ≫ cP = dP ≫ f ∧ IsColimitDiagram cP ∧
          colimitConeApex cP =
            (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up i)) ∧
          IsKappaCompactObject.{u + 1, u, u} τ (colimitConeApex cP) := by
  let : Fact κ.IsRegular := ⟨hCol.isRegular⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨K, hSmallK, hK, d, cK, hcd, hcK, ⟨eX⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  -- Shrink `K` to universe `u` and choose a cofinal `κ`-filtered poset `A : Type u` (HTT 5.3.1.18).
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  have hK₀ : IsKappaFiltered K₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj K₀) κ :=
      (isKappaFiltered_iff_of_iso eK κ).2 hK
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff K₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, hPA, j₀, hAfilt, hj₀⟩ := exists_cofinal_filteredPoset hK₀
  let : PartialOrder A := hPA
  have hAcard : IsCardinalFiltered A κ := by
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range F.obj) κ :=
      (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
        (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := hAfilt _ hSet
    exact ⟨{ pt := b, ι.app j := homOfLE (hb _ ⟨j, rfl⟩) }⟩
  -- Identify `nerve (ULift A)` with `ulift (nerve A)` and pull back `cK` along the cofinal map.
  let eN : nerve (ULift.{u + 1} A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) :=
    NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
      { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
          (fun i ↦
            let h : c.obj i.castSucc ≤ c.obj i.succ :=
              leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from h)))
        invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
          (fun i ↦
            let h : c.down.obj i.castSucc ≤ c.down.obj i.succ :=
              leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show ULift.up.{u + 1, u} (c.down.obj i.castSucc) ≤
              ULift.up.{u + 1, u} (c.down.obj i.succ) from h))
        left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
        right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
      (by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext
        intro c
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
  let j : nerve (ULift.{u + 1} A) ⟶ K :=
    eN.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ eK.hom
  have hjCof : IsCofinal j := by
    have hjLift : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map j₀) :=
      (isCofinal_cofinalLift_iff.{u, u + 1} j₀).2 hj₀
    exact (isCofinal_of_isIso eN.hom).comp (hjLift.comp (isCofinal_of_isIso eK.hom))
  let pA : nerve (ULift.{u + 1} A) ⟶ B := j ≫ d
  let cA : simplicialRightCone (nerve (ULift.{u + 1} A)) ⟶ X :=
    simplicialRightConeFunctor.map j ≫ cK
  have hcA : IsColimitDiagram cA := (hjCof.isColimitDiagram_reindex_iff cK).2 hcK
  have hcAbase : simplicialRightConeDiagram.app _ ≫ cA = pA ≫ f := by
    dsimp only [cA, pA]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, hcd, Category.assoc]
    rfl
  have hcAapex : colimitConeApex cA = cK.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    have h1 : simplicialRightConePoint.app (nerve (ULift.{u + 1} A)) ≫
        simplicialRightConeFunctor.map j = simplicialRightConePoint.app K :=
      (simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv g)
      (congrArg (· ≫ cK) h1)
    rw [Category.assoc] at h2
    refine h2.trans ?_
    rw [SSet.yonedaEquiv_comp]
    rfl
  -- Exhaust `A` by `I = SmallFilteredSubposet A κ τ` (HTT Lemma 5.4.2.8).
  let I : Type u := SmallFilteredSubposet A κ τ
  let : IsCardinalFiltered I τ := isCardinalFiltered_smallFilteredSubposet hκτ
  have hIfilt : IsKappaFiltered (nerve (ULift.{u + 1} I)) τ :=
    isKappaFiltered_uliftPoset_iff.2 inferInstance
  let : IsDirectedOrder (ULift.{u + 1} I) := ⟨fun a b ↦ by
    obtain ⟨S, hS, hSκ, hSτ⟩ := exists_small_filtered_superset hκτ (a.down.1 ∪ b.down.1)
      (hasCardinalLT_union hτ.aleph0_le a.down.2.2 b.down.2.2)
    exact ⟨ULift.up ⟨S, hSκ, hSτ⟩, fun _ hx ↦ hS (Set.mem_union_left _ hx),
      fun _ hx ↦ hS (Set.mem_union_right _ hx)⟩⟩
  let fam : ULift.{u + 1} I →o (nerve (ULift.{u + 1} A)).Subcomplex :=
    ⟨fun S ↦ subposetNerveSubcomplex S.down.1, fun _ _ h _ _ hc i ↦ h (hc i)⟩
  have hCover : (⨆ S : ULift.{u + 1} I, fam S) = ⊤ := by
    refine top_unique fun d c _ ↦ ?_
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      let pts : Set A := Set.range (fun i : Fin (n + 1) ↦ (c.obj i).down)
      have hpts : HasCardinalLT pts τ :=
        (hasCardinalLT_of_finite (Fin (n + 1)) τ hτ.aleph0_le).of_surjective
          (Set.rangeFactorization _) Set.rangeFactorization_surjective
      obtain ⟨S, hS, hSκ, hSτ⟩ := exists_small_filtered_superset hκτ pts hpts
      exact ⟨ULift.up ⟨S, hSκ, hSτ⟩, fun i ↦ hS ⟨i, rfl⟩⟩
  let F := subcomplexDiagram fam
  have hRight : IsRightAnodyne (nerveInclusion F) := by
    obtain ⟨hnd, hdeg⟩ := (simplexLiftConditions_subcomplexDiagram_iff fam).2 fun n σ ↦
      isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram fam hCover σ
    exact isRightAnodyne_nerveInclusion F hnd hdeg
  -- Construct a colimit cone for each stage `S : ULift I`.
  have hStage (S : ULift.{u + 1} I) :
      ∃ q : simplicialRightCone (F.obj S).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj S).left ≫ q = (F.obj S).hom ≫ (pA ≫ f) ∧
        IsColimitDiagram q := by
    let : IsCardinalFiltered S.down.1 κ := S.down.2.1
    let eS := subposetNerveIso S.down.1
    have hSfilt : IsKappaFiltered (F.obj S).left κ :=
      (isKappaFiltered_iff_of_iso eS κ).1 (isKappaFiltered_uliftPoset_iff.2 inferInstance)
    let : FunctorToTypes.Small.{u} (F.obj S).left := fun d ↦
      @small_of_injective _ _ (small_nerve_uliftPoset S.down.1 d) (eS.inv.app d)
        (ConcreteCategory.bijective_of_isIso (eS.inv.app d)).1
    exact hCol.exists_colimit hSfilt ((F.obj S).hom ≫ (pA ≫ f))
  choose qS hqSbase hqScol using hStage
  obtain ⟨r, hrPrefix, hrCone⟩ := exists_decomposition_extension F (pA ≫ f) qS hqSbase hqScol
  -- Transfer the colimit `cA` across the decomposition to `nerve (ULift I)` (HTT Cor 4.2.3.10).
  let vA := (simplicialUndercategoryVertexEquiv (pA ≫ f)).symm ⟨cA, hcAbase⟩
  have hvAinit : SimplicialMap.IsHInitial vA :=
    (isInfinityColimit_iff_isHInitial (pA ≫ f) vA).1
      ((isInfinityColimit_iff_isColimitDiagram (pA ≫ f) vA).2
        (by simpa [vA] using hcA))
  have hvAproj : (simplicialUndercategoryProjection (pA ≫ f)).app (op ⦋0⦌) vA =
      colimitConeApex cA := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨vI, hvIproj, hvIinit⟩ :=
    (exists_colimit_at_iff F (pA ≫ f) r hrPrefix (fun S ↦ (hrCone S).symm ▸ hqScol S)
      hRight (colimitConeApex cA)).1 ⟨vA, hvAproj, hvAinit⟩
  let cI : simplicialRightCone (nerve (ULift.{u + 1} I)) ⟶ X :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).val
  have hcIbase : simplicialRightConeDiagram.app _ ≫ cI = nerveInclusion F ≫ r :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).property
  have hcIcol : IsColimitDiagram cI :=
    (isInfinityColimit_iff_isColimitDiagram _ vI).1 ((isInfinityColimit_iff_isHInitial _ vI).2 hvIinit)
  have hcIapex : colimitConeApex cI = colimitConeApex cA := by
    have h1 : (simplicialUndercategoryProjection (nerveInclusion F ≫ r)).app (op ⦋0⦌) vI =
        colimitConeApex cI := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    exact h1.symm.trans hvIproj
  refine ⟨I, inferInstance, hIfilt, cI, hcIcol, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk
    (hcIapex.trans hcAapex)) ≪≫ eX⟩, fun i ↦ ?_⟩
  let S : ULift.{u + 1} I := ULift.up i
  let : IsCardinalFiltered S.down.1 κ := S.down.2.1
  let eS := subposetNerveIso S.down.1
  let dP : nerve (ULift.{u + 1} S.down.1) ⟶ B := eS.hom ≫ (F.obj S).hom ≫ pA
  let cP : simplicialRightCone (nerve (ULift.{u + 1} S.down.1)) ⟶ X :=
    simplicialRightConeFunctor.map eS.hom ≫ qS S
  have hcPbase : simplicialRightConeDiagram.app _ ≫ cP = dP ≫ f := by
    dsimp only [cP, dP]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eS.hom, Category.assoc]
    change eS.hom ≫ simplicialRightConeDiagram.app (F.obj S).left ≫ qS S = _
    rw [hqSbase S]
    simp only [pA, j, Category.assoc]
  have hcPcol : IsColimitDiagram cP :=
    ((isCofinal_of_isIso eS.hom).isColimitDiagram_reindex_iff (qS S)).2 (hqScol S)
  have hcPapex : colimitConeApex cP =
      (simplicialRightConeDiagram.app _ ≫ cI).app (op ⦋0⦌) (nerveEquiv.symm S) := by
    have h1 : colimitConeApex cP = colimitConeApex (qS S) := by
      have hp : simplicialRightConePoint.app (nerve (ULift.{u + 1} S.down.1)) ≫
          simplicialRightConeFunctor.map eS.hom =
          simplicialRightConePoint.app (F.obj S).left :=
        (simplicialJoinInr_naturality eS.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      exact congrArg SSet.yonedaEquiv (by
        change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eS.hom ≫ qS S = _
        rw [← Category.assoc, hp]; rfl)
    have h2 : colimitConeApex (qS S) =
        (nerveInclusion F ≫ r).app (op ⦋0⦌) (nerveEquiv.symm S) := by
      rw [← hrCone S]
      change SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj S).left ≫ coneMap F S ≫ r) = _
      rw [SSet.yonedaEquiv_comp]
      change r.app (op ⦋0⦌) ((coneMap F S).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj S).left)) =
        r.app (op ⦋0⦌) ((nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm S))
      congr 1
      exact (coneMap_vertex F S).trans rfl
    rw [h1, h2, ← hcIbase]
    rfl
  have hcPcomp : IsKappaCompactObject.{u + 1, u, u} τ (colimitConeApex cP) :=
    IsKappaCompactObject.of_isColimitDiagram_smallCardinal (hCol.of_le hτ hκτ.le)
      (hasCardinalLT_nerve_uliftPoset hτ.aleph0_le S.down.2.2) cP hcPcol fun v ↦ by
        have hv : (simplicialRightConeDiagram.app _ ≫ cP).app (op ⦋0⦌) v =
            f.app (op ⦋0⦌) (dP.app (op ⦋0⦌) v) := by rw [hcPbase]; rfl
        rw [hv]
        exact (hComp (dP.app (op ⦋0⦌) v)).of_le hτ hκτ.le
  exact ⟨S.down.1, inferInstance, S.down.2.2,
    isKappaFiltered_uliftPoset_iff.2 S.down.2.1,
    dP, cP, hcPbase, hcPcol, hcPapex, hcPcomp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every `τ`-compact object of a `κ`-accessible quasicategory (with `HasSharpCardinalBound κ τ`)
is a retract in `hX` of the colimit of a `τ`-small `κ`-filtered poset diagram in the generating
subcategory `B`. -/
theorem exists_retract_of_smallSubdiagramColimit {X B : SSet.{u + 1}} [X.Quasicategory]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    (f : B ⟶ X) (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    {x : X _⦋0⦌} (hx : IsKappaCompactObject.{u + 1, u, u} τ x) :
    ∃ (P : Type u) (_ : PartialOrder P)
      (_ : HasCardinalLT P τ) (_ : IsKappaFiltered (nerve (ULift.{u + 1} P)) κ)
      (dP : nerve (ULift.{u + 1} P) ⟶ B) (cP : simplicialRightCone (nerve (ULift.{u + 1} P)) ⟶ X),
      simplicialRightConeDiagram.app _ ≫ cP = dP ≫ f ∧ IsColimitDiagram cP ∧
      Nonempty (Retract (SSet.HomotopyCategory.mk x)
        (SSet.HomotopyCategory.mk (colimitConeApex cP))) := by
  obtain ⟨I, hPI, hIfilt, cI, hcIcol, ⟨eI⟩, hStage⟩ :=
    exists_subdiagram_decomposition hCol hτ hκτ f hComp hGen x
  let : PartialOrder I := hPI
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} I)) := small_nerve_uliftPoset I
  let y := colimitConeApex cI
  have hy : simplicialRightConePoint.app _ ≫ cI = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  obtain ⟨k, s, hs⟩ := exists_factor_along_filteredConeLeg hIfilt cI hcIcol hy hx eI.inv
  let i : I := (nerveEquiv k).down
  have hk : nerveEquiv.symm (ULift.up i) = k := Equiv.symm_apply_apply nerveEquiv k
  obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, hcPapex, _⟩ := hStage i
  rw [hk] at hcPapex
  refine ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, ⟨{
    i := s ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hcPapex.symm)
    r := eqToHom (congrArg SSet.HomotopyCategory.mk hcPapex) ≫
      SSet.HomotopyCategory.homMk (coneLegEdge cI hy k) ≫ eI.hom
    retract := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc s, hs, eI.inv_hom_id] }⟩⟩

end SubdiagramDecomposition

/-! ### Small subdiagrams at an arbitrary regular cardinal (HTT Corollary 4.2.3.11) -/

section SubcomplexDecomposition

open DiagramDecomposition

/-- The poset of `τ`-small subcomplexes of a `u`-small simplicial set has a `u`-small nerve. -/
private theorem small_nerve_smallSubcomplex (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (τ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K τ)) := by
  have hK (d : SimplexCategoryᵒᵖ) : Small.{u} (K.obj d) := inferInstance
  let mem (A : SmallSubcomplex K τ) (n : ℕ) : Set (K _⦋n⦌) := A.val.obj (op ⦋n⦌)
  have hmem : Function.Injective mem := fun A B h ↦ by
    refine Subtype.ext (Subfunctor.ext (funext fun d ↦ ?_))
    exact congrFun h d.unop.len
  have : Small.{u} (SmallSubcomplex K τ) := small_of_injective hmem
  rintro ⟨⟨n⟩⟩
  exact small_of_injective (β := Fin (n + 1) → SmallSubcomplex K τ)
    (f := fun s : ComposableArrows (SmallSubcomplex K τ) n ↦ s.obj) fun s t h ↦
      ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton)

set_option backward.isDefEq.respectTransparency false in
/-- Let `x` be a `τ`-compact object that is equivalent to the colimit of a `u`-small diagram
`K ⟶ X`, where `τ` is any regular cardinal. Then `x` is a retract in `hX` of the colimit of the
restriction of the diagram to a `τ`-small subcomplex of `K`.

The colimits over the `τ`-small subcomplexes form a `τ`-filtered diagram with colimit `x`
(HTT Corollaries 4.2.3.10 and 4.2.3.11). In contrast to `exists_retract_of_smallSubdiagramColimit`,
no relation between `τ` and an accessibility rank is needed, because all small colimits exist. -/
theorem exists_retract_of_smallSubcomplexColimit {X K : SSet.{u + 1}} [X.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    {x : X _⦋0⦌} (hx : IsKappaCompactObject.{u + 1, u, u} τ x)
    (e : SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) :
    ∃ (A : K.Subcomplex) (cA : simplicialRightCone (A : SSet.{u + 1}) ⟶ X),
      HasCardinalLT (A : SSet.{u + 1}).N τ ∧
      simplicialRightConeDiagram.app (A : SSet.{u + 1}) ≫ cA =
        A.ι ≫ simplicialRightConeDiagram.app K ≫ c ∧
      IsColimitDiagram cA ∧
      Nonempty (Retract (SSet.HomotopyCategory.mk x)
        (SSet.HomotopyCategory.mk (colimitConeApex cA))) := by
  let p : K ⟶ X := simplicialRightConeDiagram.app K ≫ c
  let F := subcomplexDiagram (smallSubcomplexFamily K τ)
  let : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K τ)) := small_nerve_smallSubcomplex K τ
  have hRight : IsRightAnodyne (nerveInclusion F) := by
    obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hτ
    exact isRightAnodyne_nerveInclusion F hnd hdeg
  -- Choose a colimit cone on every small subcomplex and extend `p` to the decomposition.
  have hStage (A : SmallSubcomplex K τ) :
      ∃ q : simplicialRightCone (F.obj A).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj A).left ≫ q = (F.obj A).hom ≫ p ∧
          IsColimitDiagram q := by
    let : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
      small_of_injective (β := K.obj d) (f := fun s : A.val.obj d ↦ s.val) Subtype.val_injective
    exact hColim ((F.obj A).hom ≫ p)
  choose q hqbase hqcol using hStage
  obtain ⟨r, hrPrefix, hrCone⟩ := exists_decomposition_extension F p q hqbase hqcol
  -- Transfer the colimit `c` to the poset of small subcomplexes.
  let vK := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hvKinit : SimplicialMap.IsHInitial vK :=
    (isInfinityColimit_iff_isHInitial p vK).1
      ((isInfinityColimit_iff_isColimitDiagram p vK).2 (by simpa [vK] using hc))
  have hvKproj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) vK = colimitConeApex c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨vI, hvIproj, hvIinit⟩ :=
    (exists_colimit_at_iff F p r hrPrefix (fun A ↦ (hrCone A).symm ▸ hqcol A)
      hRight (colimitConeApex c)).1 ⟨vK, hvKproj, hvKinit⟩
  let cI : simplicialRightCone (nerve (SmallSubcomplex K τ)) ⟶ X :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).val
  have hcIbase : simplicialRightConeDiagram.app _ ≫ cI = nerveInclusion F ≫ r :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).property
  have hcIcol : IsColimitDiagram cI := (isInfinityColimit_iff_isColimitDiagram _ vI).1
    ((isInfinityColimit_iff_isHInitial _ vI).2 hvIinit)
  have hcIapex : colimitConeApex cI = colimitConeApex c := by
    have h1 : (simplicialUndercategoryProjection (nerveInclusion F ≫ r)).app (op ⦋0⦌) vI =
        colimitConeApex cI := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    exact h1.symm.trans hvIproj
  -- Factor `x` through one stage of the `τ`-filtered diagram.
  let eI : SSet.HomotopyCategory.mk (colimitConeApex cI) ≅ SSet.HomotopyCategory.mk x :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hcIapex) ≪≫ e
  have hy : simplicialRightConePoint.app _ ≫ cI = SSet.const (colimitConeApex cI) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  obtain ⟨k, s, hs⟩ := exists_factor_along_filteredConeLeg
    (SmallSubcomplex.isKappaFiltered_nerve hτ) cI hcIcol hy hx eI.inv
  let A : SmallSubcomplex K τ := nerveEquiv k
  have hk : nerveEquiv.symm A = k := Equiv.symm_apply_apply nerveEquiv k
  have hqapex : colimitConeApex (q A) =
      (simplicialRightConeDiagram.app _ ≫ cI).app (op ⦋0⦌) k := by
    rw [hcIbase, ← hk, ← hrCone A]
    change SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj A).left ≫ coneMap F A ≫ r) = _
    rw [SSet.yonedaEquiv_comp]
    change r.app (op ⦋0⦌)
        ((coneMap F A).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj A).left)) =
      r.app (op ⦋0⦌) ((nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm A))
    congr 1
    exact (coneMap_vertex F A).trans rfl
  refine ⟨A.val, q A, A.property, hqbase A, hqcol A, ⟨{
    i := s ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hqapex.symm)
    r := eqToHom (congrArg SSet.HomotopyCategory.mk hqapex) ≫
      SSet.HomotopyCategory.homMk (coneLegEdge cI hy k) ≫ eI.hom
    retract := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc s, hs, eI.inv_hom_id] }⟩⟩

end SubcomplexDecomposition

end

end HigherToposTheory
