module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.DescentToDiscreteObjects
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Coproducts in an ∞-category are coproducts in its homotopy category

Let `q : N(Discrete A) ⋆ Δ⁰ ⟶ C` be a coproduct diagram in a quasicategory. The classes of its legs
exhibit its cone point as a coproduct in the homotopy category `hC`
(`IsCoproductDiagram.nonempty_isColimit_cofan`). The index set `A` is arbitrary. This is the dual of
`IsProductDiagram.nonempty_isLimit_fan`.

By the fibrewise criterion for colimits, the classes of morphisms from the cone point to `T` are the
components of the space of cones with cone point `T` under the discrete diagram `p`, and these are
the classes of morphisms from `p` to the constant diagram at `T` in `Fun(N(Discrete A), C)`. A
simplex of this function space is a family of simplices of `C` indexed by `A`. So a class of
morphisms of discrete diagrams is a family of classes of morphisms of `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Morphisms of discrete diagrams -/

section Discrete

variable {A : Type u} {C : SSet.{u}}

/-- Every simplex of the nerve of a discrete category is constant at its first vertex. -/
private theorem map_const_discreteVertex {m : SimplexCategoryᵒᵖ} (k : (nerve (Discrete A)).obj m) :
    (SSet.const (discreteVertex (k.obj 0).as) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete A)).app m
      (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)) = k :=
  CategoryTheory.Functor.ext (C := Fin (m.unop.len + 1)) (D := Discrete A)
    (fun i ↦ Discrete.ext (Discrete.eq_of_hom (k.map (homOfLE (Fin.zero_le i)))))
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- A family of simplices of `C` indexed by `A`, as a map from the product of the discrete nerve
with a simplex. -/
private def familyCylinder {n : ℕ} (s : A → C _⦋n⦌) :
    nerve (Discrete A) ⊗ (Δ[n] : SSet.{u}) ⟶ C where
  app m := TypeCat.ofHom fun x ↦ (SSet.yonedaEquiv.symm (s (x.1.obj 0).as)).app m x.2
  naturality {m m'} f := by
    ext x
    have h : (((nerve (Discrete A)).map f x.1).obj 0).as = (x.1.obj 0).as :=
      (Discrete.eq_of_hom (x.1.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).symm
    change (SSet.yonedaEquiv.symm (s (((nerve (Discrete A)).map f x.1).obj 0).as)).app m' _ =
      C.map f ((SSet.yonedaEquiv.symm (s (x.1.obj 0).as)).app m x.2)
    rw [h]
    exact ConcreteCategory.congr_hom
      ((SSet.yonedaEquiv.symm (s (x.1.obj 0).as)).naturality f) x.2

/-- A family of simplices of `C` is a simplex of the space of discrete diagrams. -/
private theorem exists_family_simplex {n : ℕ} (s : A → C _⦋n⦌) :
    ∃ y : ((ihom (nerve (Discrete A))).obj C) _⦋n⦌,
      ∀ a, (evalAtVertex (discreteVertex a) C).app (op ⦋n⦌) y = s a := by
  refine ⟨SSet.yonedaEquiv (curry (familyCylinder s)), fun a ↦ ?_⟩
  rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry, ← Equiv.eq_symm_apply]
  ext m x
  rfl

/-- A simplex of the space of discrete diagrams is determined by its values. -/
private theorem family_simplex_ext {n : ℕ} {y y' : ((ihom (nerve (Discrete A))).obj C) _⦋n⦌}
    (h : ∀ a, (evalAtVertex (discreteVertex a) C).app (op ⦋n⦌) y =
      (evalAtVertex (discreteVertex a) C).app (op ⦋n⦌) y') : y = y' := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  ext m ⟨k, x⟩
  have h' := h (k.obj 0).as
  apply_fun SSet.yonedaEquiv.symm at h'
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
    comp_evalAtVertex] at h'
  have h'' := ConcreteCategory.congr_hom (NatTrans.congr_app h' m) x
  have hk := map_const_discreteVertex k
  have key (F : nerve (Discrete A) ⊗ (Δ[n] : SSet.{u}) ⟶ C) :
      (CartesianMonoidalCategory.lift (SSet.const (discreteVertex (k.obj 0).as)) (𝟙 _) ≫
        F).app m x =
        F.app m (k, x) :=
    congrArg (F.app m) (Prod.ext hk rfl)
  exact (key _).symm.trans (h''.trans (key _))

/-- **Morphisms of discrete diagrams, existence.** A family of morphisms between the values of two
discrete diagrams is a morphism of diagrams. -/
private theorem exists_family_edge {f g : nerve (Discrete A) ⟶ C}
    (e : ∀ a, Edge (f.app (op ⦋0⦌) (discreteVertex a)) (g.app (op ⦋0⦌) (discreteVertex a))) :
    ∃ h : Edge (functionSpaceVertexEquiv _ C f) (functionSpaceVertexEquiv _ C g),
      ∀ a, functionSpaceEdgeValue h (discreteVertex a) = e a := by
  obtain ⟨y, hy⟩ := exists_family_simplex fun a ↦ (e a).edge
  have hδ (i : Fin 2) (a : A) : (evalAtVertex (discreteVertex a) C).app (op ⦋0⦌)
      (((ihom (nerve (Discrete A))).obj C).δ i y) = C.δ i (e a).edge := by
    rw [← hy a]
    exact ConcreteCategory.congr_hom
      ((evalAtVertex (discreteVertex a) C).naturality (SimplexCategory.δ i).op) y
  exact ⟨Edge.mk y
    (family_simplex_ext fun a ↦ ((hδ 1 a).trans (e a).src_eq).trans
      (eval_functionSpaceVertex f _).symm)
    (family_simplex_ext fun a ↦ ((hδ 0 a).trans (e a).tgt_eq).trans
      (eval_functionSpaceVertex g _).symm), fun a ↦ Edge.ext (hy a)⟩

/-- **Morphisms of discrete diagrams, uniqueness.** Two morphisms of discrete diagrams with
homotopic values are homotopic. -/
private theorem homMk_eq_of_family [C.Quasicategory] {f g : nerve (Discrete A) ⟶ C}
    {h h' : Edge (functionSpaceVertexEquiv _ C f) (functionSpaceVertexEquiv _ C g)}
    (hh : ∀ a, homMk (functionSpaceEdgeValue h (discreteVertex a)) =
      homMk (functionSpaceEdgeValue h' (discreteVertex a))) : homMk h = homMk h' := by
  have t (a : A) := compStruct_of_homMk_comp_eq
    (show homMk (functionSpaceEdgeValue h (discreteVertex a)) ≫ homMk (Edge.id _) =
      homMk (functionSpaceEdgeValue h' (discreteVertex a)) by
        rw [HomotopyCategory.homMk_id, Category.comp_id, hh])
  obtain ⟨y, hy⟩ := exists_family_simplex fun a ↦ (t a).some.simplex
  have hδ (i : Fin 3) (a : A) : (evalAtVertex (discreteVertex a) C).app (op ⦋1⦌)
      (((ihom (nerve (Discrete A))).obj C).δ i y) = C.δ i (t a).some.simplex := by
    rw [← hy a]
    exact ConcreteCategory.congr_hom
      ((evalAtVertex (discreteVertex a) C).naturality (SimplexCategory.δ i).op) y
  have hc : Edge.CompStruct h (Edge.id (functionSpaceVertexEquiv _ C g)) h' :=
    { simplex := y
      d₂ := family_simplex_ext fun a ↦ (hδ 2 a).trans (t a).some.d₂
      d₀ := family_simplex_ext fun a ↦ ((hδ 0 a).trans (t a).some.d₀).trans (by
        rw [Edge.id_edge, ← eval_functionSpaceVertex g (discreteVertex a)]
        exact (ConcreteCategory.congr_hom ((evalAtVertex (discreteVertex a) C).naturality
          (SimplexCategory.σ (0 : Fin 1)).op) _).symm)
      d₁ := family_simplex_ext fun a ↦ (hδ 1 a).trans (t a).some.d₁ }
  have := HomotopyCategory.homMk_comp_homMk hc
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at this

end Discrete

/-! ### Coproduct diagrams -/

namespace IsCoproductDiagram

variable {A : Type u} {C : SSet.{u}} [C.Quasicategory]
  {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C}

omit [C.Quasicategory] in
/-- The value of the restriction of a cone to the diagram. -/
private theorem functionSpaceEdgeValue_restrict {K : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (T : C _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber q (SSet.const T)) (k : K _⦋0⦌) :
    (functionSpaceEdgeValue (coneFiberEdge _ T
        (v ≫ simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const T)))
          k).edge =
      (functionSpaceEdgeValue (coneFiberEdge q T v)
        ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)).edge := by
  rw [functionSpaceEdgeValue_coneFiberEdge, functionSpaceEdgeValue_coneFiberEdge,
    thinConeProbe_restrict, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, Category.comp_id, SSet.const_comp]

/-- **Existence.** A family of morphisms in the homotopy category from the values of a coproduct
diagram is given by a morphism from the cone point. -/
theorem exists_leg_comp (hq : IsCoproductDiagram q) {T : C _⦋0⦌}
    (φ : ∀ a : A, HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) ⟶
      HomotopyCategory.mk T) :
    ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk T,
      ∀ a, homMk (colimitConeLeg q (discreteVertex a)) ≫ χ = φ a := by
  let K := nerve (Discrete A)
  let r := simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const T)
  let x₁ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))
  choose e he using fun a ↦ exists_edge_of_homotopyCategory_hom
    (φ a ≫ eqToHom (congrArg HomotopyCategory.mk
      (const_app_vertex (X := K) T (discreteVertex a)).symm))
  obtain ⟨h, hh⟩ := exists_family_edge (f := colimitConeDiagram q) (g := SSet.const T) e
  have hφ (a : A) : homMk (functionSpaceEdgeValue h (discreteVertex a)) =
      φ a ≫ eqToHom (congrArg HomotopyCategory.mk (const_app_vertex T _).symm) :=
    (congrArg homMk (hh a)).trans (he a)
  obtain ⟨v₀, hv₀⟩ := exists_homMk_coneFiberEdge_eq _ T h
  have hr : Function.Bijective (mapπ₀ r) :=
    bijective_mapπ₀_of_homotopyInverse ((isColimitDiagram_iff_coneFiberRestriction q).1 hq T)
  obtain ⟨y, hy⟩ := hr.2 (π₀.mk (SSet.yonedaEquiv v₀))
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective y
  have hv : homMk (coneFiberEdge _ T (v ≫ r)) = homMk h :=
    ((homMk_coneFiberEdge_eq_iff _ T (v ≫ r) v₀).2
      ((congrArg π₀.mk (SSet.yonedaEquiv_comp v r)).trans hy)).trans hv₀
  let χ : Edge (colimitConeApex q) T :=
    (functionSpaceEdgeValue (coneFiberEdge q T v) x₁).ofEq (SSet.yonedaEquiv_comp _ _).symm
      (const_app_vertex T x₁)
  refine ⟨homMk χ, fun a ↦ ?_⟩
  let k : K _⦋0⦌ := discreteVertex a
  let m : Edge ((colimitConeDiagram q).app (op ⦋0⦌) k) T :=
    (functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k).ofEq rfl (const_app_vertex T k)
  have hm : homMk m = φ a := by
    have h₁ := homMk_reindex (e := functionSpaceEdgeValue (coneFiberEdge _ T (v ≫ r)) k) (e' := m)
      rfl (const_app_vertex T k) rfl
    rw [homMk_functionSpaceEdgeValue_eq hv, hφ, eqToHom_refl, Category.id_comp, cancel_mono] at h₁
    exact h₁.symm
  have hn := functionSpaceEdgeValue_naturality (coneFiberEdge q T v) (rightConeEdge k)
  obtain ⟨h₁, h₂⟩ := homMk_map_const T (rightConeEdge k)
  let m' := (functionSpaceEdgeValue (coneFiberEdge q T v)
    ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)).ofEq rfl
      ((const_app_vertex T _).trans (const_app_vertex T x₁).symm)
  rw [← hm]
  refine homMk_triangle_congr (m := m') rfl rfl (functionSpaceEdgeValue_restrict q T v k).symm
    (hn.trans ?_)
  have h₃ := homMk_reindex (e := functionSpaceEdgeValue (coneFiberEdge q T v)
    ((simplicialJoinInl K (Δ[0] : SSet.{u})).app _ k)) (e' := m') rfl
      ((const_app_vertex T _).trans (const_app_vertex T x₁).symm) rfl
  rw [h₂]
  exact (congrArg (· ≫ eqToHom h₁) h₃).trans (by simp)

/-- **Uniqueness.** Two morphisms in the homotopy category from the cone point of a coproduct
diagram are equal if their composites with all legs are. -/
theorem hom_ext (hq : IsCoproductDiagram q) {T : C _⦋0⦌}
    {χ χ' : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk T}
    (h : ∀ a, homMk (colimitConeLeg q (discreteVertex a)) ≫ χ =
      homMk (colimitConeLeg q (discreteVertex a)) ≫ χ') : χ = χ' := by
  obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom χ'
  let K := nerve (Discrete A)
  let r := simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const T)
  let x₁ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))
  -- Extend a morphism from the cone point to the whole cone.
  have hext (a : Edge (colimitConeApex q) T) : ∃ v,
      (functionSpaceEdgeValue (coneFiberEdge q T v) x₁).edge = a.edge := by
    obtain ⟨v, hv⟩ := exists_thinConeProbe_eq (simplicialJoinInr K Δ[0] ≫ q) T
      ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm a.edge) (by
        rw [← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc,
          Iso.inv_hom_id_assoc, a.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]) (by
        rw [← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
          Iso.inv_hom_id_assoc, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    refine ⟨v ≫ colimitConeApexFiberSection q T, ?_⟩
    have hr := thinConeProbe_restrict q (simplicialJoinInr K Δ[0]) T
      (v ≫ colimitConeApexFiberSection q T)
    rw [Category.assoc, colimitConeApexFiberSection_restriction, Category.comp_id, hv] at hr
    rw [functionSpaceEdgeValue_coneFiberEdge, const_yonedaEquiv, ← hr, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := hext a
  obtain ⟨w, hw⟩ := hext b
  have hK : homMk (coneFiberEdge _ T (v ≫ r)) = homMk (coneFiberEdge _ T (w ≫ r)) := by
    refine homMk_eq_of_family fun c ↦ ?_
    let k : K _⦋0⦌ := discreteVertex c
    refine homMk_congr (functionSpaceEdgeValue_restrict q T v k).symm
      (functionSpaceEdgeValue_restrict q T w k).symm ?_
    have hn (v) := functionSpaceEdgeValue_naturality (coneFiberEdge q T v) (rightConeEdge k)
    obtain ⟨h₁, h₂⟩ := homMk_map_const T (rightConeEdge k)
    rw [h₂] at hn
    rw [← cancel_mono (eqToHom h₁), ← hn, ← hn]
    exact homMk_comp_congr rfl hv.symm hw.symm (h c)
  have hr : Function.Bijective (mapπ₀ r) :=
    bijective_mapπ₀_of_homotopyInverse ((isColimitDiagram_iff_coneFiberRestriction q).1 hq T)
  have hvw : π₀.mk (SSet.yonedaEquiv v) = π₀.mk (SSet.yonedaEquiv w) :=
    hr.1 ((homMk_coneFiberEdge_eq_iff _ T _ _).1 hK)
  exact homMk_congr hv hw (homMk_functionSpaceEdgeValue_eq
    ((homMk_coneFiberEdge_eq_iff _ T _ _).2 hvw) x₁)

/-- **The cone point of a coproduct diagram is a coproduct in the homotopy category.** The index set
is arbitrary. -/
theorem nonempty_isColimit_cofan (hq : IsCoproductDiagram q) :
    Nonempty (IsColimit (Cofan.mk (HomotopyCategory.mk (colimitConeApex q)) fun a : A ↦
      homMk (colimitConeLeg q (discreteVertex a)))) := by
  choose desc hdesc using fun s : Cofan fun a : A ↦ HomotopyCategory.mk
    ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) ↦
      hq.exists_leg_comp (T := HomotopyCategory.objEquiv s.pt) s.inj
  exact ⟨Cofan.IsColimit.mk _ desc hdesc fun s m hm ↦
    hq.hom_ext fun a ↦ (hm a).trans (hdesc s a).symm⟩

end IsCoproductDiagram

end

end HigherToposTheory
