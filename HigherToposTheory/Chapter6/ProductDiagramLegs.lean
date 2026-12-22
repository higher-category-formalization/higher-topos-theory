module

public import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter2.OvercategoryCoproducts
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.CechMonomorphism
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Products in an ∞-category are products in its homotopy category

Let `q : Δ⁰ ⋆ N(Discrete A) ⟶ C` be a product diagram in a quasicategory. The classes of its legs
exhibit its cone point as a product in the homotopy category `hC`
(`IsProductDiagram.nonempty_isLimit_fan`). The index set `A` is arbitrary. This is the only
information on products that is needed to compare an arbitrary product diagram with an iterated
pullback.

The proof uses that the slice `C_{/p}` of a discrete diagram `p` is the product over `C` of the
slices at the values of `p`. So a commutative triangle over each value of `p`, all with the same
first side `r`, gives an edge of `C_{/p}` over `r`. The vertex of `C_{/p}` given by `q` is final.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Legs of left cones -/

section Legs

variable {K C : SSet.{u}}

/-- The cone point of a left cone. -/
abbrev limitConeApex (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q)

/-- The leg at the vertex `k` of a left cone `q` on `K`, as an edge from the cone point to the value
of `q` at `k`. -/
def limitConeLeg (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (k : K _⦋0⦌) :
    Edge (limitConeApex q) ((simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q).app (op ⦋0⦌) k) :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
        simplicialJoinInr_naturality, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const])

/-- The leg at `k` is the restriction of the cone to the join of the cone point with `k`. -/
theorem limitConeLeg_edge (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (k : K _⦋0⦌) :
    (limitConeLeg q k).edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q) := by
  rfl

/-- The legs of the image of a cone under a functor. -/
theorem homMk_limitConeLeg_comp {J C D : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) J ⟶ C)
    (F : C ⟶ D) (k : J _⦋0⦌) : homMk (limitConeLeg (q ≫ F) k) =
      (mapHomotopyCategory F).map (homMk (limitConeLeg q k)) := by
  rfl

end Legs

/-! ### Edges of the slice of a discrete diagram -/

private theorem joinStdIso_left_point (i : Fin 2) :
    stdSimplex.δ.{u} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [h, CategoryTheory.Functor.map_id] at hn
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact hn.symm

section Discrete

variable {A : Type u} {C : SSet.{u}}

/-- The vertex of the nerve of a discrete category given by an element. -/
abbrev discreteVertex (a : A) : (nerve (Discrete A)) _⦋0⦌ := (Functor.const _).obj ⟨a⟩

private theorem const_discreteVertex (a : A) :
    (SSet.const (discreteVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete A)) =
      discreteNerveVertex A a :=
  (SSet.yonedaEquiv_symm_zero _).symm

private def isColimitDiscreteVertices (A : Type u) :
    IsColimit (Cofan.mk (nerve (Discrete A)) fun a : A ↦
      (SSet.const (discreteVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete A))) :=
  (coproductIsCoproduct fun _ : A ↦ (Δ[0] : SSet.{u})).ofIsoColimit
    (Cofan.ext (discreteNerveIsoCoproduct A).symm fun a ↦ by
      exact (discreteNerveIsoCoproduct_inv_comp_ι A a).trans (const_discreteVertex a).symm)

variable (p : nerve (Discrete A) ⟶ C)

/-- The restriction of the slice over a discrete diagram to the slice at one value. -/
private def sliceValue (a : A) : simplicialOvercategory p ⟶
    simplicialOvercategory (SSet.const (p.app (op ⦋0⦌) (discreteVertex a)) :
      (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (SSet.const (discreteVertex a)) (SSet.const_comp _ _)

variable {p}

private theorem slice_hom_ext {T : SSet.{u}} {f g : T ⟶ simplicialOvercategory p}
    (h : f ≫ simplicialOvercategoryProjection p = g ≫ simplicialOvercategoryProjection p)
    (h' : ∀ a, f ≫ sliceValue p a = g ≫ sliceValue p a) : f = g := by
  have hl := isLimit_simplicialOvercategoryRestrictionFan _ (isColimitDiscreteVertices A) p
    (fun a ↦ SSet.const (p.app (op ⦋0⦌) (discreteVertex a))) fun _ ↦ SSet.const_comp _ _
  let F : Over.mk (f ≫ simplicialOvercategoryProjection p) ⟶
    Over.mk (simplicialOvercategoryProjection p) := Over.homMk f rfl
  let G : Over.mk (f ≫ simplicialOvercategoryProjection p) ⟶
    Over.mk (simplicialOvercategoryProjection p) := Over.homMk g h.symm
  exact congrArg CommaMorphism.left
    (Fan.IsLimit.hom_ext hl F G fun a ↦ Over.OverMorphism.ext (h' a))

private theorem exists_slice_hom {T : SSet.{u}} (r : T ⟶ C)
    (g : ∀ a : A, T ⟶ simplicialOvercategory (SSet.const (p.app (op ⦋0⦌) (discreteVertex a)) :
      (Δ[0] : SSet.{u}) ⟶ C))
    (hg : ∀ a, g a ≫ simplicialOvercategoryProjection _ = r) :
    ∃ f : T ⟶ simplicialOvercategory p, f ≫ simplicialOvercategoryProjection p = r ∧
      ∀ a, f ≫ sliceValue p a = g a := by
  have hl := isLimit_simplicialOvercategoryRestrictionFan _ (isColimitDiscreteVertices A) p
    (fun a ↦ SSet.const (p.app (op ⦋0⦌) (discreteVertex a))) fun _ ↦ SSet.const_comp _ _
  let G (a : A) : Over.mk r ⟶ Over.mk (simplicialOvercategoryProjection _) :=
    Over.homMk (g a) (hg a)
  let f := Fan.IsLimit.lift hl G
  exact ⟨f.left, Over.w f, fun a ↦ congrArg CommaMorphism.left (Fan.IsLimit.fac hl G a)⟩

/-- A commutative triangle is an edge of the slice over its last vertex. -/
private theorem exists_slice_edge {x y z : C _⦋0⦌} {r : Edge x y} {g : Edge y z} {f : Edge x z}
    (t : Edge.CompStruct r g f) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C),
      e ≫ simplicialOvercategoryProjection _ = SSet.yonedaEquiv.symm r.edge ∧
        stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm (overcategoryVertex f) ∧
          stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm (overcategoryVertex g) := by
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
  have hσ (i : Fin 3) : stdSimplex.δ i ≫ σ = SSet.yonedaEquiv.symm (C.δ i t.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hz : simplicialJoinInr _ _ ≫ (simplicialJoinStdIso 1 0).hom ≫ σ = SSet.const z := by
    have h := simplicialJoinInr_naturality (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at h
    rw [← h, ← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
      Category.assoc, ← Category.assoc (simplicialJoinStdIso 0 0).inv, ← joinStdIso_left_point]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change stdSimplex.δ 0 ≫ stdSimplex.δ (0 : Fin 3) ≫ σ = _
    rw [hσ, t.d₀, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let e := (simplicialOvercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
    ⟨(simplicialJoinStdIso 1 0).hom ≫ σ, hz⟩
  have he : (simplicialOvercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) Δ[1] e).val =
      (simplicialJoinStdIso 1 0).hom ≫ σ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have key (i : Fin 2) {w : C _⦋0⦌} (k : Edge w z) (hk : C.δ i.castSucc t.simplex = k.edge) :
      stdSimplex.δ i ≫ e = SSet.yonedaEquiv.symm (overcategoryVertex k) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, he,
      ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, ← hk, ← hσ]
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← joinStdIso_left_point]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨e, ?_, key 1 f t.d₁, key 0 g t.d₀⟩
  have h₂ : simplicialJoinInl _ _ ≫ (simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ.{u} (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [simplicialOvercategoryProjection_homEquiv, he, ← Category.assoc, h₂, hσ, t.d₂]

private theorem projection_sliceValue (x : (simplicialOvercategory p) _⦋0⦌) (a : A) :
    (simplicialOvercategoryProjection _).app (op ⦋0⦌) ((sliceValue p a).app (op ⦋0⦌) x) =
      (simplicialOvercategoryProjection p).app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (simplicialOvercategoryRestrict_projection (SSet.const (discreteVertex a))
      (SSet.const_comp _ p)) (op ⦋0⦌)) x

/-- The leg at `a` of a vertex of the slice over a discrete diagram. -/
private def sliceLeg (x : (simplicialOvercategory p) _⦋0⦌) (a : A) :
    Edge ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)
      (p.app (op ⦋0⦌) (discreteVertex a)) :=
  (overVertexEdgeStruct _ ((sliceValue p a).app (op ⦋0⦌) x)).ofEq
    (projection_sliceValue x a) rfl

private theorem overcategoryVertex_sliceLeg (x : (simplicialOvercategory p) _⦋0⦌) (a : A) :
    overcategoryVertex (sliceLeg x a) = (sliceValue p a).app (op ⦋0⦌) x := by
  have h {w y z : C _⦋0⦌} (e : Edge w z) (hy : w = y) :
      overcategoryVertex (e.ofEq hy rfl) = overcategoryVertex e := by
    subst hy
    rfl
  exact (h _ _).trans (overcategoryVertex_overVertexEdgeStruct _ _)

/-- A morphism `r : y ⟶ y'` compatible with the legs of two vertices of the slice over a discrete
diagram is an edge between them. -/
private theorem exists_edge_slice [C.Quasicategory] {x x' : (simplicialOvercategory p) _⦋0⦌}
    (r : Edge ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x'))
    (h : ∀ a, homMk r ≫ homMk (sliceLeg x' a) = homMk (sliceLeg x a)) :
    ∃ e : Edge x x', e.map (simplicialOvercategoryProjection p) = r := by
  have t (a : A) := compStruct_of_homMk_comp_eq (h a)
  choose e he₂ he₁ he₀ using fun a ↦ exists_slice_edge (t a).some
  obtain ⟨f, hf, hf'⟩ := exists_slice_hom _ e he₂
  have key (i : Fin 2) (w : (simplicialOvercategory p) _⦋0⦌)
      (hw : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm r.edge =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection p).app (op ⦋0⦌) w))
      (hw' : ∀ a, stdSimplex.δ i ≫ e a =
        SSet.yonedaEquiv.symm (overcategoryVertex (sliceLeg w a))) :
      stdSimplex.δ i ≫ f = SSet.yonedaEquiv.symm w := by
    refine slice_hom_ext ?_ fun a ↦ ?_
    · rw [Category.assoc, hf, hw, SSet.yonedaEquiv_symm_comp]
    · rw [Category.assoc, hf', hw', overcategoryVertex_sliceLeg, SSet.yonedaEquiv_symm_comp]
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, Edge.ext ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key 1 x r.δ_one_yonedaEquiv_symm he₁,
      Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, key 0 x' r.δ_zero_yonedaEquiv_symm he₀,
      Equiv.apply_symm_apply]
  · change (simplicialOvercategoryProjection p).app (op ⦋1⦌) (SSet.yonedaEquiv f) = r.edge
    rw [← SSet.yonedaEquiv_comp, hf, Equiv.apply_symm_apply]

private theorem homMk_map_comp_sliceLeg {x x' : (simplicialOvercategory p) _⦋0⦌} (e : Edge x x')
    (a : A) : homMk (e.map (simplicialOvercategoryProjection p)) ≫ homMk (sliceLeg x' a) =
      homMk (sliceLeg x a) := by
  have h {y y' z z' v : C _⦋0⦌} {r : Edge y y'} {g : Edge y' v} {f : Edge y v} (hy : y = z)
      (hy' : y' = z') (r' : Edge z z') (hr : r.edge = r'.edge) (hf : homMk r ≫ homMk g = homMk f) :
      homMk r' ≫ homMk (g.ofEq hy' rfl) = homMk (f.ofEq hy rfl) := by
    subst hy hy'
    rwa [← Edge.ext hr]
  refine h _ _ _ ?_ (overEdge_comp_homMk _ (e.map (sliceValue p a)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (simplicialOvercategoryRestrict_projection (SSet.const (discreteVertex a))
      (SSet.const_comp _ p)) (op ⦋1⦌)) e.edge

/-- Every family of morphisms from `w` to the values of a discrete diagram is the family of legs of
a vertex of the slice. -/
private theorem exists_slice_vertex {w : C _⦋0⦌}
    (f : ∀ a : A, Edge w (p.app (op ⦋0⦌) (discreteVertex a))) :
    ∃ x : (simplicialOvercategory p) _⦋0⦌, (simplicialOvercategoryProjection p).app (op ⦋0⦌) x = w ∧
      ∀ a, (sliceLeg x a).edge = (f a).edge := by
  obtain ⟨x, hx, hx'⟩ := exists_slice_hom (SSet.yonedaEquiv.symm w)
    (fun a ↦ SSet.yonedaEquiv.symm (overcategoryVertex (f a))) fun a ↦ by
      rw [SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_overcategoryVertex]
  refine ⟨SSet.yonedaEquiv x, ?_, fun a ↦ ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hx, Equiv.apply_symm_apply]
  · change (overVertexEdgeStruct _ _).edge = _
    rw [← SSet.yonedaEquiv_comp, hx', Equiv.apply_symm_apply,
      overVertexEdgeStruct_overcategoryVertex]

section Final

variable [C.Quasicategory] {x : (simplicialOvercategory p) _⦋0⦌}

private theorem exists_comp_sliceLeg (hx : IsFinal _ x) {w : C _⦋0⦌}
    (φ : ∀ a : A, HomotopyCategory.mk w ⟶
      HomotopyCategory.mk (p.app (op ⦋0⦌) (discreteVertex a))) :
    ∃ χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x),
      ∀ a, χ ≫ homMk (sliceLeg x a) = φ a := by
  have hφ (a : A) : ∃ f : Edge w (p.app (op ⦋0⦌) (discreteVertex a)), homMk f = φ a :=
    exists_edge_of_homotopyCategory_hom (φ a)
  choose f hf using hφ
  obtain ⟨y, rfl, hy⟩ := exists_slice_vertex f
  obtain ⟨e, he₁, he₀⟩ := hx.exists_hom y
  refine ⟨homMk ((Edge.mk e he₁ he₀).map (simplicialOvercategoryProjection p)), fun a ↦ ?_⟩
  rw [homMk_map_comp_sliceLeg, ← hf, Edge.ext (hy a)]

private theorem hom_ext_sliceLeg (hx : IsFinal _ x) {w : C _⦋0⦌}
    {χ χ' : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)}
    (h : ∀ a, χ ≫ homMk (sliceLeg x a) = χ' ≫ homMk (sliceLeg x a)) : χ = χ' := by
  let := quasicategory_simplicialOvercategory p
  have hφ (a : A) : ∃ f : Edge w (p.app (op ⦋0⦌) (discreteVertex a)),
      homMk f = χ ≫ homMk (sliceLeg x a) :=
    exists_edge_of_homotopyCategory_hom (χ ≫ homMk (sliceLeg x a))
  choose f hf using hφ
  obtain ⟨y, rfl, hy⟩ := exists_slice_vertex f
  have hy' (a : A) : homMk (sliceLeg y a) = χ ≫ homMk (sliceLeg x a) := by
    rw [← hf, Edge.ext (hy a)]
  obtain ⟨r, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨r', rfl⟩ := exists_edge_of_homotopyCategory_hom χ'
  obtain ⟨e, rfl⟩ := exists_edge_slice r fun a ↦ (hy' a).symm
  obtain ⟨e', rfl⟩ := exists_edge_slice r' fun a ↦ (h a).symm.trans (hy' a).symm
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal x).1
    ((isTruncatedObject_neg_two_iff_isFinal x).2 hx)).isTerminal_homotopyCategory
  exact congrArg (mapHomotopyCategory (simplicialOvercategoryProjection p)).map
    (hterm.hom_ext (homMk e) (homMk e'))

end Final

end Discrete

/-! ### Product diagrams -/

namespace IsProductDiagram

variable {A : Type u} {C : SSet.{u}} {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C}

private theorem exists_slice_final (hq : IsProductDiagram q) :
    ∃ x : (simplicialOvercategory (simplicialJoinInr _ _ ≫ q)) _⦋0⦌, IsFinal _ x ∧
      ∃ i : HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (limitConeApex q),
          ∀ a, i.hom ≫ homMk (limitConeLeg q (discreteVertex a)) = homMk (sliceLeg x a) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ q
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hx : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm x)).val = q := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have key {y : C _⦋0⦌} (hy : (simplicialOvercategoryProjection _).app (op ⦋0⦌) x = y)
      (l : ∀ a : A, Edge y (p.app (op ⦋0⦌) (discreteVertex a)))
      (hl : ∀ a, (sliceLeg x a).edge = (l a).edge) :
      ∃ i : HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk y, ∀ a, i.hom ≫ homMk (l a) = homMk (sliceLeg x a) := by
    subst hy
    exact ⟨Iso.refl _, fun a ↦ by rw [Edge.ext (hl a), Iso.refl_hom, Category.id_comp]⟩
  refine ⟨x, hq, key ?_ _ fun a ↦ ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv, hx,
      Equiv.symm_apply_apply]
  · change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv _ _).val) = SSet.yonedaEquiv _
    rw [simplicialOvercategoryVertexEquiv_apply_val, sliceValue, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, hx]

variable [C.Quasicategory]

/-- **Existence.** A family of morphisms in the homotopy category to the values of a product
diagram is given by a morphism to the cone point. -/
theorem exists_comp_leg (hq : IsProductDiagram q) {w : C _⦋0⦌}
    (φ : ∀ a : A, HomotopyCategory.mk w ⟶
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) :
    ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (limitConeApex q),
      ∀ a, χ ≫ homMk (limitConeLeg q (discreteVertex a)) = φ a := by
  obtain ⟨x, hx, i, hi⟩ := hq.exists_slice_final
  obtain ⟨χ, hχ⟩ := exists_comp_sliceLeg hx φ
  exact ⟨χ ≫ i.hom, fun a ↦ by rw [Category.assoc, hi, hχ]⟩

/-- **Uniqueness.** Two morphisms in the homotopy category to the cone point of a product diagram
are equal if their composites with all legs are. -/
theorem hom_ext (hq : IsProductDiagram q) {w : C _⦋0⦌}
    {χ χ' : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (limitConeApex q)}
    (h : ∀ a, χ ≫ homMk (limitConeLeg q (discreteVertex a)) =
      χ' ≫ homMk (limitConeLeg q (discreteVertex a))) : χ = χ' := by
  obtain ⟨x, hx, i, hi⟩ := hq.exists_slice_final
  rw [← cancel_mono i.inv]
  refine hom_ext_sliceLeg hx fun a ↦ ?_
  simpa only [← hi, Category.assoc, Iso.inv_hom_id_assoc] using h a

/-- **The cone point of a product diagram is a product in the homotopy category.** The index set
is arbitrary. -/
theorem nonempty_isLimit_fan (hq : IsProductDiagram q) :
    Nonempty (IsLimit (Fan.mk (HomotopyCategory.mk (limitConeApex q)) fun a : A ↦
      homMk (limitConeLeg q (discreteVertex a)))) := by
  choose lift hlift using fun s : Fan fun a : A ↦ HomotopyCategory.mk
    ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) ↦
      hq.exists_comp_leg (w := HomotopyCategory.objEquiv s.pt) s.proj
  exact ⟨Fan.IsLimit.mk _ lift hlift fun s m hm ↦
    hq.hom_ext fun a ↦ (hm a).trans (hlift s a).symm⟩

end IsProductDiagram

end

end HigherToposTheory
