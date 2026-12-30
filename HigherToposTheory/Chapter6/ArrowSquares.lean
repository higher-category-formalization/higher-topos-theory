module

public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-!
# Squares and Cartesian arrows in the homotopy category

A square in an ∞-category `C` is an edge of `Fun(Δ¹, C)`, and it is a pullback square exactly when
this edge is Cartesian over the evaluation at the target. This file gives criteria for pullback
squares which only use the homotopy category of `C`. They are applied in `SliceCounitSquares` to the
unit and the counit of the adjunction of a slice.

- `IsCartesianHom p`: a morphism of the homotopy category is `p`-Cartesian if some edge in its class
  is. It is invariant under composition with isomorphisms.
- `IsHoProduct`: a pair of morphisms with source `x` exhibits `x` as a product in the homotopy
  category.
- `isPullbackSquare_of_isHoProduct`, `isPullbackSquare_of_comp_isHoProduct`: over a final object, a
  square is a pullback square if its two projections are product projections.
- `isPullbackSquare_of_comp_isIso`, `isIso_top_of_isPullbackSquare`: pullback squares and
  equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (arrowEndpoint IsFinal boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (evaluatedEdge comparison compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

/-! ### Cartesian morphisms in the homotopy category -/

section Cartesian

variable {E S : SSet.{u}} [E.Quasicategory] [S.Quasicategory]

/-- Every morphism of the homotopy category between vertices is the class of an edge. -/
theorem exists_homMk_eq {a b : E _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    ∃ f : Edge a b, homMk f = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- A morphism of the homotopy category of `E` is `p`-Cartesian if some edge in its class is. -/
def IsCartesianHom (p : E ⟶ S) {v w : E _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) : Prop :=
  ∃ Q : Edge v w, homMk Q = φ ∧ IsCartesianEdge p (SSet.yonedaEquiv.symm Q.edge)

variable {p : E ⟶ S} [InnerFibration p]

private theorem isCartesianEdge_iff_of_comp {a b c : E _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (hg : IsCartesianEdge p (SSet.yonedaEquiv.symm g.edge))
    (w : homMk f ≫ homMk g = homMk h) :
    IsCartesianEdge p (SSet.yonedaEquiv.symm f.edge) ↔
      IsCartesianEdge p (SSet.yonedaEquiv.symm h.edge) := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
  have := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p
    (SSet.yonedaEquiv.symm t.simplex) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact hg)
  rwa [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, t.d₁] at this

/-- Being Cartesian depends only on the class of an edge in the homotopy category. -/
theorem isCartesianHom_homMk_iff {v w : E _⦋0⦌} (Q : Edge v w) :
    IsCartesianHom p (homMk Q) ↔ IsCartesianEdge p (SSet.yonedaEquiv.symm Q.edge) := by
  refine ⟨fun ⟨Q', h, hQ'⟩ ↦ ?_, fun h ↦ ⟨Q, rfl, h⟩⟩
  refine (isCartesianEdge_iff_of_comp (g := Edge.id w) ?_ (f := Q') (h := Q) ?_).1 hQ'
  · exact isPCartesianEdge_id p w
  · rw [HomotopyCategory.homMk_id, Category.comp_id, h]

/-- HTT Proposition 2.4.1.7 in the homotopy category. -/
theorem IsCartesianHom.comp_iff {a b c : E _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b}
    {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (hψ : IsCartesianHom p ψ) :
    IsCartesianHom p (φ ≫ ψ) ↔ IsCartesianHom p φ := by
  obtain ⟨g, rfl, hg⟩ := hψ
  obtain ⟨f, rfl⟩ := exists_homMk_eq φ
  obtain ⟨h, hh⟩ := exists_homMk_eq (homMk f ≫ homMk g)
  rw [← hh, isCartesianHom_homMk_iff, isCartesianHom_homMk_iff]
  exact (isCartesianEdge_iff_of_comp hg hh.symm).symm

/-- Isomorphisms are Cartesian. -/
theorem isCartesianHom_of_isIso {a b : E _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b} (h : IsIso φ) : IsCartesianHom p φ := by
  obtain ⟨f, rfl⟩ := exists_homMk_eq φ
  exact ⟨f, rfl, ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p f).1 h).1⟩

omit [E.Quasicategory] in
/-- A Cartesian morphism over an isomorphism is an isomorphism. -/
theorem IsCartesianHom.isIso {a b : E _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b} (hφ : IsCartesianHom p φ)
    (h : IsIso ((mapHomotopyCategory p).map φ)) : IsIso φ := by
  obtain ⟨f, rfl, hf⟩ := hφ
  exact (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p f).2 ⟨hf, h⟩

end Cartesian

/-! ### Arrows with a final target -/

/-- An arrow with final target is a relatively final object for evaluation at the source. -/
private theorem exists_lift_of_isFinal_target {C : SSet.{u}} {n : ℕ}
    (b : (∂Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hb : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) (b.app (op ⦋0⦌) (boundaryLastVertex _))))
    (σ : (Δ[n + 2] : SSet.{u}) ⟶ C) (hσ : ∂Δ[n + 2].ι ≫ σ = b ≫ arrowEndpoint C 0) :
    ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      ∂Δ[n + 2].ι ≫ τ = b ∧ τ ≫ arrowEndpoint C 0 = σ := by
  let x₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let P : (Δ[1] : SSet.{u}).Subcomplex := Subcomplex.range (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ _)
  have hP : P.ι = SSet.const x₀ := by
    ext d ⟨_, y, rfl⟩
    rfl
  let T := (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  have hev {K : SSet.{u}} (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
      e ≫ arrowEndpoint C i = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ uncurry e :=
    comp_evalAtVertex _ e
  let U := Subcomplex.unionProd P T
  let H := Subcomplex.unionProd.isPushout P T
  have hc : P.ι ▷ T.toSSet ≫ uncurry b =
      P.toSSet ◁ T.ι ≫ snd P.toSSet (Δ[n + 2] : SSet.{u}) ≫ σ := by
    have h₁ : P.ι ▷ T.toSSet = snd _ _ ≫ lift (SSet.const x₀) (𝟙 _) := by
      rw [hP]
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [whiskerLeft_snd_assoc, hσ, hev, h₁, Category.assoc]
  let φ : U.toSSet ⟶ C := H.desc (uncurry b) (snd _ _ ≫ σ) hc
  have hφ₁ : Subcomplex.unionProd.ι₁ P T ≫ φ = uncurry b := H.inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ P T ≫ φ = snd _ _ ≫ σ := H.inr_desc _ _ _
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have onto : Function.Surjective (U.ι.app (op ⦋0⦌)) := by
    intro a
    refine ⟨⟨a, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩, rfl⟩
    rw [SSet.boundary_obj_eq_univ 0 (n + 2) (by omega)]
    exact Set.mem_univ _
  obtain ⟨h, hh⟩ := hb.exists_extension_of_mono U.ι φ onto (by
    intro d c
    obtain ⟨x, hx⟩ := onto (((Δ[1] : SSet.{u}) ⊗ Δ[n + 2]).map
      (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op c.simplex)
    have hs : Function.Surjective (SSet.stdSimplex.asOrderHom c.simplex.2) := by
      by_contra hn
      exact c.notMem ⟨⟨c.simplex, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hn)⟩, rfl⟩
    have hlast : SSet.stdSimplex.asOrderHom c.simplex.2 (Fin.last (d + 1)) = Fin.last _ := by
      obtain ⟨k, hk⟩ := hs (Fin.last _)
      apply le_antisymm (Fin.le_last _)
      rw [← hk]
      exact (SSet.stdSimplex.asOrderHom c.simplex.2).monotone (Fin.le_last k)
    have hone : SSet.stdSimplex.asOrderHom c.simplex.1 (Fin.last (d + 1)) = 1 := by
      by_contra hn
      have h0 : SSet.stdSimplex.asOrderHom c.simplex.1 (Fin.last (d + 1)) = 0 :=
        (by decide : ∀ i : Fin 2, i ≠ 1 → i = 0) _ hn
      refine c.notMem ⟨⟨c.simplex, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)⟩, rfl⟩
      refine ⟨(Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋d + 1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      apply SSet.stdSimplex.ext
      intro j
      have : SSet.stdSimplex.asOrderHom c.simplex.1 j ≤ 0 := by
        rw [← h0]
        exact (SSet.stdSimplex.asOrderHom c.simplex.1).monotone (Fin.le_last j)
      exact (Fin.le_zero_iff.1 this).symm
    refine ⟨x, hx, ?_⟩
    have hx' : x = (Subcomplex.unionProd.ι₁ P T).app (op ⦋0⦌) (z, boundaryLastVertex _) := by
      apply Subtype.ext
      refine hx.trans (Prod.ext ?_ ?_)
      · apply SSet.stdSimplex.ext
        intro j
        exact hone
      · apply SSet.stdSimplex.ext
        intro j
        exact hlast
    have h₁ : φ.app (op ⦋0⦌) ((Subcomplex.unionProd.ι₁ P T).app (op ⦋0⦌)
        (z, boundaryLastVertex _)) = (uncurry b).app (op ⦋0⦌) (z, boundaryLastVertex _) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ (op ⦋0⦌)) _
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hev b 1) (op ⦋0⦌))
      (boundaryLastVertex _)
    rw [hx']
    exact h₁.trans h₂.symm)
  refine ⟨curry h, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← hφ₁, ← hh, ← Category.assoc]
    rfl
  · rw [hev, uncurry_curry]
    have h₁ : lift (SSet.const x₀) (𝟙 (Δ[n + 2] : SSet.{u})) =
        lift (Subcomplex.toRange (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ _) |> fun k ↦
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ k) (𝟙 _) ≫ Subcomplex.unionProd.ι₂ P T ≫ U.ι := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · rfl
    rw [h₁, Category.assoc, Category.assoc, hh, hφ₂, lift_snd_assoc, Category.id_comp]

/-- The class of an edge in the homotopy category commutes with maps. -/
private theorem map_homMk {C D : SSet.{u}} (F : C ⟶ D) {a b : C _⦋0⦌} (f : Edge a b) :
    (mapHomotopyCategory F).map (homMk f) = homMk (f.map F) :=
  rfl

/-- Morphisms of arrows into an arrow with final target are determined by their sources. -/
theorem arrowHom_ext_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hw : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) w))
    {φ ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (h : (mapHomotopyCategory (arrowEndpoint C 0)).map φ =
      (mapHomotopyCategory (arrowEndpoint C 0)).map ψ) : φ = ψ := by
  obtain ⟨f, rfl⟩ := exists_homMk_eq φ
  obtain ⟨g, rfl⟩ := exists_homMk_eq ψ
  rw [map_homMk, map_homMk] at h
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
    (show homMk (f.map (arrowEndpoint C 0)) ≫ homMk (Edge.id _) = homMk (g.map (arrowEndpoint C 0))
      by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  let T : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :=
    ![SSet.yonedaEquiv.symm (Edge.id w).edge, SSet.yonedaEquiv.symm g.edge,
      SSet.yonedaEquiv.symm f.edge]
  obtain ⟨b, hb⟩ := exists_boundary_of_faces T (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact g.δ_zero_yonedaEquiv_symm.trans (Edge.id w).δ_zero_yonedaEquiv_symm.symm
    · exact f.δ_zero_yonedaEquiv_symm.trans (Edge.id w).δ_one_yonedaEquiv_symm.symm
    · exact absurd hij (by decide)
    · exact f.δ_one_yonedaEquiv_symm.trans g.δ_one_yonedaEquiv_symm.symm)
  have hb₀ : boundary.ι (0 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (Edge.id w).edge := hb 0
  have hb₁ : boundary.ι (1 : Fin 3) ≫ b = SSet.yonedaEquiv.symm g.edge := hb 1
  have hb₂ : boundary.ι (2 : Fin 3) ≫ b = SSet.yonedaEquiv.symm f.edge := hb 2
  have hlast : b.app (op ⦋0⦌) (boundaryLastVertex 1) = w := by
    have h₁ : SSet.yonedaEquiv.symm (boundaryLastVertex.{u} 1) =
        stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply Subtype.ext
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl
    have h₂ : SSet.yonedaEquiv.symm (boundaryLastVertex.{u} 1) ≫ b = SSet.yonedaEquiv.symm w := by
      rw [h₁, Category.assoc, hb₀]
      exact (Edge.id w).δ_zero_yonedaEquiv_symm
    rw [SSet.yonedaEquiv_symm_comp] at h₂
    exact SSet.yonedaEquiv.symm.injective h₂
  have hmap {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (k : Edge v w) :
      SSet.yonedaEquiv.symm k.edge ≫ arrowEndpoint C 0 =
        SSet.yonedaEquiv.symm (k.map (arrowEndpoint C 0)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hid : (Edge.id ((arrowEndpoint C 0).app (op ⦋0⦌) w)).edge =
      ((Edge.id w).map (arrowEndpoint C 0)).edge :=
    (NatTrans.naturality_apply (arrowEndpoint C 0) (SimplexCategory.σ 0).op w).symm
  obtain ⟨τ, hτ, -⟩ := exists_lift_of_isFinal_target b (by rwa [hlast])
    (SSet.yonedaEquiv.symm t.simplex) (by
      apply boundary.hom_ext
      intro i
      rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases i
      · exact (congrArg SSet.yonedaEquiv.symm (t.d₀.trans hid)).trans
          ((hmap _).symm.trans (congrArg (· ≫ arrowEndpoint C 0) hb₀.symm))
      · exact (congrArg SSet.yonedaEquiv.symm t.d₁).trans
          ((hmap _).symm.trans (congrArg (· ≫ arrowEndpoint C 0) hb₁.symm))
      · exact (congrArg SSet.yonedaEquiv.symm t.d₂).trans
          ((hmap _).symm.trans (congrArg (· ≫ arrowEndpoint C 0) hb₂.symm)))
  have hface (i : Fin 3) : ((ihom (Δ[1] : SSet.{u})).obj C).δ i (SSet.yonedaEquiv τ) =
      SSet.yonedaEquiv (T i) := by
    rw [← hb, ← hτ, ← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
  let c : Edge.CompStruct f (Edge.id w) g := Edge.CompStruct.mk (SSet.yonedaEquiv τ)
    ((hface 2).trans (Equiv.apply_symm_apply _ _)) ((hface 0).trans (Equiv.apply_symm_apply _ _))
    ((hface 1).trans (Equiv.apply_symm_apply _ _))
  have := HomotopyCategory.homMk_comp_homMk c
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at this

/-! ### Arrows in the homotopy category -/

section Arrows

variable {C : SSet.{u}} [C.Quasicategory]

/-- The class in the homotopy category of the arrow given by a vertex of `Fun(Δ¹, C)`. -/
abbrev arrowClass {C : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) :=
  homMk (evaluatedEdge v)

/-- The source of a morphism of arrows. -/
abbrev sourceMap {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) w) :=
  (mapHomotopyCategory (arrowEndpoint C 0)).map φ

/-- The target of a morphism of arrows. -/
abbrev targetMap {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w) :=
  (mapHomotopyCategory (arrowEndpoint C 1)).map φ

omit [C.Quasicategory] in
theorem sourceMap_comp_arrowClass {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    sourceMap φ ≫ arrowClass w = arrowClass v ≫ targetMap φ :=
  LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality φ

/-- A commutative square of the homotopy category lifts to a morphism of arrows. -/
theorem exists_arrowHom {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (x : HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) w))
    (y : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w))
    (h : x ≫ arrowClass w = arrowClass v ≫ y) :
    ∃ φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w, sourceMap φ = x ∧ targetMap φ = y := by
  have := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_full C
  obtain ⟨φ, hφ⟩ := (comparison C).map_surjective
    (X := HomotopyCategory.mk v) (Y := HomotopyCategory.mk w) (Arrow.homMk x y h)
  exact ⟨φ, congrArg CommaMorphism.left hφ, congrArg CommaMorphism.right hφ⟩

/-- A morphism of arrows is an isomorphism if its source and its target are. -/
theorem isIso_arrowHom {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) (h₀ : IsIso (sourceMap φ))
    (h₁ : IsIso (targetMap φ)) : IsIso φ := by
  have :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_reflectsIsomorphisms C
  have : IsIso ((comparison C).map φ).left := h₀
  have : IsIso ((comparison C).map φ).right := h₁
  have : IsIso ((comparison C).map φ) := Arrow.isIso_of_isIso_left_of_isIso_right _
  exact isIso_of_reflects_iso φ (comparison C)

/-- The weak universal property of a pullback square in the homotopy category. -/
theorem IsCartesianHom.exists_hom {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) {a : C _⦋0⦌}
    (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v))
    (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) w))
    (h : f ≫ targetMap φ = g ≫ arrowClass w) :
    ∃ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v),
      k ≫ arrowClass v = f ∧ k ≫ sourceMap φ = g := by
  obtain ⟨F, rfl, hF⟩ := hφ
  have he (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      (evaluatedEdge v).edge = (arrowVertexEdge v).edge :=
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).trans
      (arrowVertexEdge_edge_eq v).symm
  exact exists_hom_to_pullback_ofEq F hF (he v) rfl rfl (he w) f g h

/-- **Pullback squares over a final object are products.** Let `φ` be a morphism from the arrow
`x ⟶ a` to the arrow `b ⟶ t`, where `t` is final. If `x`, with its maps to `a` and `b`, is a product
of `a` and `b` in the homotopy category, then the square `φ` is a pullback square. -/
theorem isCartesianHom_of_isProduct (hC : IsCartesianFibration (arrowEndpoint C 1))
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hw : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) w))
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (hex : ∀ (a : C _⦋0⦌)
      (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v))
      (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) w)),
      ∃ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v),
        k ≫ arrowClass v = f ∧ k ≫ sourceMap φ = g)
    (huniq : ∀ (a : C _⦋0⦌)
      (k l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v)),
      k ≫ arrowClass v = l ≫ arrowClass v → k ≫ sourceMap φ = l ≫ sourceMap φ → k = l) :
    IsCartesianHom (arrowEndpoint C 1) φ := by
  have : InnerFibration (arrowEndpoint C 1) := hC.innerFibration
  -- A Cartesian morphism `ψ : v' ⟶ w` with the same target as `φ`.
  obtain ⟨v', ψ, hψ, j, hj, hjψ⟩ : ∃ (v' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
      (ψ : HomotopyCategory.mk v' ⟶ HomotopyCategory.mk w), IsCartesianHom (arrowEndpoint C 1) ψ ∧
      ∃ j : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶
        HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v'), IsIso j ∧
        j ≫ targetMap ψ = targetMap φ := by
    obtain ⟨f, rfl⟩ := exists_homMk_eq φ
    obtain ⟨F, hF₀, hF₁, hF⟩ := hC.2 (SSet.yonedaEquiv.symm (f.map (arrowEndpoint C 1)).edge)
      (SSet.yonedaEquiv.symm w) (by
        rw [(f.map (arrowEndpoint C 1)).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp])
    let v' := (((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv F))
    have hw' : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv F) = w := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hF₀, Equiv.apply_symm_apply]
    let Q : Edge v' w := Edge.mk (SSet.yonedaEquiv F) rfl hw'
    have hQ : (Q.map (arrowEndpoint C 1)).edge = (f.map (arrowEndpoint C 1)).edge := by
      change (arrowEndpoint C 1).app _ (SSet.yonedaEquiv F) = _
      rw [← SSet.yonedaEquiv_comp, hF₁, Equiv.apply_symm_apply]
    have hv' : (arrowEndpoint C 1).app (op ⦋0⦌) v' = (arrowEndpoint C 1).app (op ⦋0⦌) v :=
      (Q.map (arrowEndpoint C 1)).src_eq.symm.trans
        ((congrArg (C.δ 1) hQ).trans (f.map (arrowEndpoint C 1)).src_eq)
    refine ⟨v', homMk Q, ⟨Q, rfl, ?_⟩, eqToHom (congrArg _ hv'.symm), inferInstance, ?_⟩
    · change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
      rwa [Equiv.symm_apply_apply]
    · have key {a b c : C _⦋0⦌} (e : Edge a c) (e' : Edge b c) (h : a = b) (he : e.edge = e'.edge) :
          eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk e' = homMk e := by
        subst h
        rw [Edge.ext he, eqToHom_refl, Category.id_comp]
      exact key _ _ hv'.symm hQ.symm
  have hsq {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {a : C _⦋0⦌}
      (x : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) w))
      (y : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w)) :
      x ≫ arrowClass w = y := by
    obtain ⟨ht⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hw).isTerminal_homotopyCategory
    exact ht.hom_ext _ _
  obtain ⟨χ, hχ₁, hχ₀⟩ := hψ.exists_hom (arrowClass v ≫ j) (sourceMap φ) (hsq (v := v) _ _).symm
  obtain ⟨k, hk₀, hk₁⟩ := exists_arrowHom χ j hχ₁
  obtain ⟨m, hm₁, hm₀⟩ := hex _ (arrowClass v' ≫ inv j) (sourceMap ψ)
  obtain ⟨l, hl₀, hl₁⟩ := exists_arrowHom m (inv j) hm₁
  have hkψ : k ≫ ψ = φ := arrowHom_ext_of_isFinal hw (by
    rw [Functor.map_comp]
    exact (congrArg (· ≫ sourceMap ψ) hk₀).trans hχ₀)
  have hlφ : l ≫ φ = ψ := arrowHom_ext_of_isFinal hw (by
    rw [Functor.map_comp]
    exact (congrArg (· ≫ sourceMap φ) hl₀).trans hm₀)
  have h₁ : IsIso (k ≫ l) := by
    apply isIso_arrowHom
    · have : sourceMap (k ≫ l) = 𝟙 _ := by
        refine (Functor.map_comp _ k l).trans ?_
        change sourceMap k ≫ sourceMap l = _
        rw [hk₀, hl₀]
        apply huniq
        · rw [Category.assoc, hm₁, ← Category.assoc, hχ₁, Category.assoc, IsIso.hom_inv_id,
            Category.comp_id, Category.id_comp]
        · rw [Category.assoc, hm₀, hχ₀, Category.id_comp]
      rw [this]
      infer_instance
    · have : targetMap (k ≫ l) = 𝟙 _ := by
        refine (Functor.map_comp _ k l).trans ?_
        change targetMap k ≫ targetMap l = _
        rw [hk₁, hl₁, IsIso.hom_inv_id]
      rw [this]
      infer_instance
  have h₂ : IsIso (l ≫ k) := by
    refine IsCartesianHom.isIso (p := arrowEndpoint C 1) ?_ ?_
    · rw [← hψ.comp_iff, Category.assoc, hkψ, hlφ]
      exact hψ
    · have : targetMap (l ≫ k) = 𝟙 _ := by
        refine (Functor.map_comp _ l k).trans ?_
        change targetMap l ≫ targetMap k = _
        rw [hk₁, hl₁, IsIso.inv_hom_id]
      change IsIso (targetMap (l ≫ k))
      rw [this]
      infer_instance
  have hk : IsIso k := by
    have : IsSplitMono k := ⟨⟨⟨l ≫ inv (k ≫ l), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
    have : IsSplitEpi k := ⟨⟨⟨inv (l ≫ k) ≫ l, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi k
  rw [← hkψ, hψ.comp_iff]
  exact isCartesianHom_of_isIso hk

end Arrows

/-! ### Squares with prescribed sides -/

section Squares

/-- Two morphisms of the homotopy category exhibit `x` as a product of `a` and `b`. -/
@[expose] def IsHoProduct {C : SSet.{u}} {x a b : C _⦋0⦌}
    (p : HomotopyCategory.mk x ⟶ HomotopyCategory.mk a)
    (q : HomotopyCategory.mk x ⟶ HomotopyCategory.mk b) : Prop :=
  ∀ w : C _⦋0⦌, Function.Bijective fun k : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x ↦
    (k ≫ p, k ≫ q)

theorem IsHoProduct.symm {C : SSet.{u}} {x a b : C _⦋0⦌}
    {p : HomotopyCategory.mk x ⟶ HomotopyCategory.mk a}
    {q : HomotopyCategory.mk x ⟶ HomotopyCategory.mk b} (h : IsHoProduct p q) :
    IsHoProduct q p :=
  fun w ↦ Prod.swap_bijective.comp (h w)

variable {C : SSet.{u}}

private theorem evaluatedEdge_edge_eq (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (evaluatedEdge v).edge = (arrowVertexEdge v).edge :=
  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).trans
    (arrowVertexEdge_edge_eq v).symm

private theorem eq_of_evaluatedEdge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (h : (evaluatedEdge v).edge = (evaluatedEdge w).edge) : v = w := by
  rw [evaluatedEdge_edge_eq, evaluatedEdge_edge_eq, arrowVertexEdge_edge_eq,
    arrowVertexEdge_edge_eq] at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

private theorem exists_eq_evaluatedEdge {x a : C _⦋0⦌} (xa : Edge x a)
    {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (h : xa.edge = (arrowVertexEdge v).edge) :
    x = (arrowEndpoint C 0).app (op ⦋0⦌) v ∧ a = (arrowEndpoint C 1).app (op ⦋0⦌) v ∧
      xa.edge = (evaluatedEdge v).edge := by
  rw [← evaluatedEdge_edge_eq] at h
  exact ⟨xa.src_eq.symm.trans ((congrArg (C.δ 1) h).trans (evaluatedEdge v).src_eq),
    xa.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans (evaluatedEdge v).tgt_eq), h⟩

/-- A square is a morphism of arrows from its left side to its right side. -/
private theorem exists_edge_of_sides [C.Quasicategory] {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    ∃ (v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (F : Edge v w),
      (IsPullbackSquare s ↔ IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge)) ∧
      (x = (arrowEndpoint C 0).app (op ⦋0⦌) v ∧ a = (arrowEndpoint C 1).app (op ⦋0⦌) v ∧
        xa.edge = (evaluatedEdge v).edge) ∧
      (b = (arrowEndpoint C 0).app (op ⦋0⦌) w ∧ c = (arrowEndpoint C 1).app (op ⦋0⦌) w ∧
        bc.edge = (evaluatedEdge w).edge) ∧
      xb.edge = (F.map (arrowEndpoint C 0)).edge ∧ ac.edge = (F.map (arrowEndpoint C 1)).edge := by
  obtain ⟨v, w, F, hF, h₁, h₂, h₃, h₄⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  refine ⟨v, w, F, ?_, exists_eq_evaluatedEdge xa h₁, exists_eq_evaluatedEdge bc h₄, h₂, h₃⟩
  rw [hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]

variable [C.Quasicategory]

private theorem isCartesianHom_of_isHoProduct (hC : IsCartesianFibration (arrowEndpoint C 1))
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hw : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) w))
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (h : IsHoProduct (arrowClass v) (sourceMap φ)) : IsCartesianHom (arrowEndpoint C 1) φ := by
  refine isCartesianHom_of_isProduct hC hw φ (fun a f g ↦ ?_) fun a k l h₁ h₂ ↦
    (h a).1 (Prod.ext h₁ h₂)
  obtain ⟨k, hk⟩ := (h a).2 (f, g)
  exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩

/-- A square whose last corner is final and which exhibits its first corner as a product in the
homotopy category is a pullback square. -/
theorem isPullbackSquare_of_isHoProduct (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (hc : IsFinal C c)
    (hp : IsHoProduct (homMk xa) (homMk xb)) : IsPullbackSquare s := by
  have : InnerFibration (arrowEndpoint C 1) := hC.innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, h₁⟩, ⟨rfl, rfl, h₂⟩, h₃, h₄⟩ := exists_edge_of_sides h
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₃
  rw [hF, ← isCartesianHom_homMk_iff]
  exact isCartesianHom_of_isHoProduct hC hc _ hp

/-- Let `s₁` and `s₂` be adjacent squares
```
  x ⟶ b ⟶ y
  ↓     ↓     ↓
  a ⟶ c ⟶ d
```
such that `s₂` is a pullback square and `d` is final. If `x` is a product of `a` and `y` in the
homotopy category, then `s₁` is a pullback square. -/
theorem isPullbackSquare_of_comp_isHoProduct (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} {b_y : Edge b y} {cd : Edge c d} {yd : Edge y d}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc b_y cd yd)
    (hs : IsPullbackSquare s₂) (hd : IsFinal C d)
    (hp : IsHoProduct (homMk xa) (homMk xb ≫ homMk b_y)) : IsPullbackSquare s₁ := by
  have : InnerFibration (arrowEndpoint C 1) := hC.innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, h₁'⟩, ⟨rfl, rfl, h₂'⟩, h₃, h₄⟩ := exists_edge_of_sides h₁
  obtain ⟨_, z, G, hG, ⟨-, -, h₅⟩, ⟨rfl, rfl, h₆⟩, h₇, h₈⟩ := exists_edge_of_sides h₂
  obtain rfl := eq_of_evaluatedEdge (h₂'.symm.trans h₅)
  obtain rfl := Edge.ext h₁'
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₇
  rw [hG, ← isCartesianHom_homMk_iff] at hs
  rw [hF, ← isCartesianHom_homMk_iff, ← hs.comp_iff]
  refine isCartesianHom_of_isHoProduct hC hd _ ?_
  rw [sourceMap, Functor.map_comp]
  exact hp

/-- Let `s₁` and `s₂` be adjacent squares
```
  x ⟶ b ⟶ y
  ↓     ↓     ↓
  a ⟶ c ⟶ d
```
such that `s₂` is a pullback square. If the composites `x ⟶ y` and `a ⟶ d` are equivalences,
then `s₁` is a pullback square. -/
theorem isPullbackSquare_of_comp_isIso (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} {b_y : Edge b y} {cd : Edge c d} {yd : Edge y d}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc b_y cd yd)
    (hs : IsPullbackSquare s₂) (h₀ : IsIso (homMk xb ≫ homMk b_y))
    (h₁' : IsIso (homMk ac ≫ homMk cd)) : IsPullbackSquare s₁ := by
  have : InnerFibration (arrowEndpoint C 1) := hC.innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, -⟩, ⟨rfl, rfl, h₂'⟩, h₃, h₄⟩ := exists_edge_of_sides h₁
  obtain ⟨_, z, G, hG, ⟨-, -, h₅⟩, ⟨rfl, rfl, h₆⟩, h₇, h₈⟩ := exists_edge_of_sides h₂
  obtain rfl := eq_of_evaluatedEdge (h₂'.symm.trans h₅)
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₇
  obtain rfl := Edge.ext h₄
  obtain rfl := Edge.ext h₈
  rw [hG, ← isCartesianHom_homMk_iff] at hs
  rw [hF, ← isCartesianHom_homMk_iff, ← hs.comp_iff]
  refine isCartesianHom_of_isIso (isIso_arrowHom _ ?_ ?_)
  · rw [sourceMap, Functor.map_comp]
    exact h₀
  · rw [targetMap, Functor.map_comp]
    exact h₁'

/-- In a pullback square whose lower side is an equivalence the upper side is an equivalence. -/
theorem isIso_top_of_isPullbackSquare {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (hs : IsPullbackSquare s) (hac : IsIso (homMk ac)) :
    IsIso (homMk xb) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, -⟩, ⟨rfl, rfl, -⟩, h₃, h₄⟩ := exists_edge_of_sides h
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₄
  rw [hF, ← isCartesianHom_homMk_iff] at hs
  have := hs.isIso hac
  exact inferInstanceAs (IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map (homMk F)))

/-- In two adjacent pullback squares the upper composite is an equivalence if the lower composite
is one. -/
theorem isIso_top_of_adjacent_isPullbackSquare
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} {b_y : Edge b y} {cd : Edge c d} {yd : Edge y d}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc b_y cd yd)
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂) (h : IsIso (homMk ac ≫ homMk cd)) :
    IsIso (homMk xb ≫ homMk b_y) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, -⟩, ⟨rfl, rfl, h₂'⟩, h₃, h₄⟩ := exists_edge_of_sides h₁
  obtain ⟨_, z, G, hG, ⟨-, -, h₅⟩, ⟨rfl, rfl, h₆⟩, h₇, h₈⟩ := exists_edge_of_sides h₂
  obtain rfl := eq_of_evaluatedEdge (h₂'.symm.trans h₅)
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₇
  obtain rfl := Edge.ext h₄
  obtain rfl := Edge.ext h₈
  rw [hG, ← isCartesianHom_homMk_iff] at hs₂
  rw [hF, ← isCartesianHom_homMk_iff, ← hs₂.comp_iff] at hs₁
  have h' : IsIso ((mapHomotopyCategory (arrowEndpoint C 1)).map (homMk F ≫ homMk G)) := by
    rw [Functor.map_comp]
    exact h
  have := hs₁.isIso h'
  have key : IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map (homMk F ≫ homMk G)) :=
    inferInstance
  rw [Functor.map_comp] at key
  exact key

end Squares

end SliceClassification

end

end HigherToposTheory
