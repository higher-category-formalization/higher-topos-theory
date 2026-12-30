module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.AccessibleFunctorSmallData
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter2.NCategories
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-!
# The ∞-categories `Acc_κ` and `Acc` of accessible ∞-categories

Formalization of [HTT Definition 5.4.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)
(April 9, 2017, printed p. 427, PDF p. 445), together with the uniform-rank observation of
[HTT Remark 5.4.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444) (printed
pp. 426–427) and the general subcategory-of-`Cat_∞` infrastructure needed for downstream
constructions (HTT Propositions 5.4.2.15 and 5.4.2.17, which are not proved here).

Note on the printed text of Definition 5.4.2.14(2): HTT prints "accessible" and `Acc` where
"`κ`-accessible" and `Acc_κ` are meant; the formalization states the intended `κ`-indexed
condition (`IsAccKappaFunctor`).

Consolidation onto mounted `Chapter5/PresentableSubcategories`,
`Chapter5/AccessibleFunctorsDefinition`, and `Chapter5/AccessibleFunctorSmallData`
(`exists_sharpThreshold_smallData_of_accessibleFunctor` and
`exists_smallDataCardinal_of_accessibleFunctor`) follows `@Yonoha`'s consolidation notes in
[PR #1568 comment 8021785404](https://github.com/higher-category-formalization/higher-topos-theory/pull/1568#issuecomment-8021785404).

## Main definitions and theorems

* **Homotopy category of `Cat_∞`** (`catInfinity.edgeFunctor`,
  `catInfinity.edgeOfFunctor`, `catInfinity.homMk_eq_iff_areHomotopic`,
  `catInfinity.homMk_comp_eq_iff_areHomotopic`,
  `catInfinity.isIso_homMk_iff_categoricalEquivalences`): edges of `catInfinity.{u}` correspond
  to functors `C ⟶ D`, equality in `catInfinity.{u}.HomotopyCategory` is homotopy
  `AreHomotopic`, composition is composition up to homotopy, and isomorphisms in
  `catInfinity.{u}.HomotopyCategory` are precisely categorical equivalences.
* **Subcategories of `Cat_∞`** (`CatInfinitySubcategorySpec`, `catInfinitySubcategoryOfSpec`,
  `catInfinitySubcategoryOfSpec_homotopyCategory_equiv`): any predicate on small quasicategories
  and homotopy-invariant multiplicative predicate on functors defines a subcategory of
  `catInfinity.{u}` via the HTT §1.2.11 homotopy-category pullback (`homotopySubcategory`),
  hence an inner fibration into `catInfinity.{u}` and a quasicategory whose homotopy category is
  equivalent to the specified subcategory.
* **Accessible & `κ`-accessible functor predicates**: reuses `IsAccessibleFunctor` and
  `IsSmallKappaContinuous.{of_le, comp, comp_max}` from `Chapter5/PresentableSubcategories`
  (noting that `IsAccessibleFunctor` omits the accessible-domain requirement of Definition 5.4.2.5,
  which is supplied separately on vertices of `acc`), delegates
  `IsSmallKappaContinuous.{id, of_areHomotopic, of_categoricalEquivalences}` to
  `Chapter5/AccessibleFunctorsDefinition`, and defines `IsAccKappaFunctor`.
* **HTT Remark 5.4.2.13 (`exists_accKappa_of_isAccessibleFunctor`,
  `exists_accKappa_of_simplex`)**: for any accessible functor `F : C ⟶ D` between accessible
  ∞-categories (and more generally for any finite simplex of `largeCatInfinity.{u}` whose
  vertices are accessible ∞-categories and whose edges are accessible functors), there exists a
  single `u`-small regular cardinal `κ` such that every vertex is `κ`-accessible and every edge
  is `κ`-continuous and preserves `κ`-compact objects.
* **HTT Definition 5.4.2.14 (`accKappa`, `acc`)**:
  - `accKappa.{u} κ : (largeCatInfinity.{u}).Subcomplex` is the replete subcategory of
    `largeCatInfinity.{u}` spanned by `κ`-accessible ∞-categories and `κ`-continuous functors
    preserving `κ`-compact objects.
  - `acc.{u} : (largeCatInfinity.{u}).Subcomplex := ⨆ (κ : Cardinal.{u}) (_ : κ.IsRegular), accKappa.{u} κ`
    is literally the union `⋃_κ Acc_κ ⊆ \widehat{Cat}_∞`.
  - By Remark 5.4.2.13, `acc.{u}` coincides with the HTT §1.2.11 subcategory of
    `largeCatInfinity.{u}` spanned by all accessible ∞-categories and all accessible functors
    (`acc_eq_catInfinitySubcategory`). Consequently both `accKappa.{u} κ` and `acc.{u}` are
    replete subcategories of `largeCatInfinity.{u}`, their inclusions are inner fibrations, and
    both are quasicategories.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Quasicategory homotopy-category helpers and `Cat_∞` -/

section QuasicategoryHomotopyHelpers

private theorem sset_map_comp_apply {X : SSet.{v}} {a b c : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj a) :
    X.map (f ≫ g) x = X.map g (X.map f x) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

private theorem sset_map_id_apply {X : SSet.{v}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem homMk_surjective_of_quasicategory {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : X.HomotopyCategory} (m : a ⟶ b),
      ∃ e : X.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

private def edgeClassComparison (X : SSet.{u}) [X.Quasicategory] :
    X.HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
    (fun _ ↦ Truncated.HomotopyCategory₂.homMk_id _)
    (fun h ↦ h.homotopyCategory₂_fac)

private theorem exists_leftHomotopy_of_homMk_eq {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e₁ e₂ : X.Edge x y}
    (h : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
    Nonempty (Edge.CompStruct e₁ (.id y) e₂) := by
  have maps (p : X.Edge x y) :
      (edgeClassComparison X).map (HomotopyCategory.homMk p) =
        Truncated.HomotopyCategory₂.homMk p.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun c ↦ c.homotopyCategory₂_fac) p.toTruncated
  have h2 : Truncated.HomotopyCategory₂.homMk e₁.toTruncated =
      Truncated.HomotopyCategory₂.homMk e₂.toTruncated :=
    (maps e₁).symm.trans ((congrArg (edgeClassComparison X).map h).trans (maps e₂))
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp h2
  exact ⟨Edge.CompStruct.ofTruncated t⟩

private theorem exists_compStruct_of_homMk_comp {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {e₁ : X.Edge x y} {e₂ : X.Edge y z} {e₃ : X.Edge x z}
    (h : HomotopyCategory.homMk e₁ ≫ HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₃) :
    Nonempty (Edge.CompStruct e₁ e₂ e₃) := by
  obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
  have hComp : HomotopyCategory.homMk (Edge.ofTruncated p) = HomotopyCategory.homMk e₃ :=
    (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm.trans h
  obtain ⟨t⟩ := exists_leftHomotopy_of_homMk_eq hComp
  exact ⟨(Edge.CompStruct.ofTruncated hp).unique' t⟩

private theorem isIso_homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : X.Edge x y) (hx : x = x') (hy : y = y')
    (he : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk (e.ofEq hx hy)) := by
  subst hx hy
  exact he

end QuasicategoryHomotopyHelpers

namespace catInfinity

private abbrev liftMap {A B : SSet.{u}} (f : A ⟶ B) :
    (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ (SSet.uliftFunctor.{u + 1, u}).obj B :=
  (SSet.uliftFunctor.{u + 1, u}).map f

/-- The functor `C ⟶ D` corresponding to an edge of `catInfinity.{u}` from `x` to `y`. -/
def edgeFunctor {x y : catInfinity.{u} _⦋0⦌} (e : catInfinity.{u}.Edge x y) :
    (vertexEquiv x).1 ⟶ (vertexEquiv y).1 :=
  edgeEquiv (vertexEquiv x) (vertexEquiv y)
    ⟨SSet.yonedaEquiv.symm e.edge,
      by
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact congrArg vertexEquiv e.src_eq,
      by
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact congrArg vertexEquiv e.tgt_eq⟩

/-- Construct an edge of `catInfinity.{u}` from a functor `f : C ⟶ D`. -/
def edgeOfFunctor {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    catInfinity.{u}.Edge (vertexEquiv.symm C) (vertexEquiv.symm D) :=
  Edge.mk (SSet.yonedaEquiv ((edgeEquiv C D).symm f).val)
    (vertexEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      have hNat : catInfinity.{u}.δ 1 (SSet.yonedaEquiv ((edgeEquiv C D).symm f).val) =
          SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            ((edgeEquiv C D).symm f).val) :=
        SSet.yonedaEquiv_naturality _ _
      exact (congrArg vertexEquiv hNat).trans ((edgeEquiv C D).symm f).property.1))
    (vertexEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      have hNat : catInfinity.{u}.δ 0 (SSet.yonedaEquiv ((edgeEquiv C D).symm f).val) =
          SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
            ((edgeEquiv C D).symm f).val) :=
        SSet.yonedaEquiv_naturality _ _
      exact (congrArg vertexEquiv hNat).trans ((edgeEquiv C D).symm f).property.2))

theorem edgeFunctor_ofEq {x y x' y' : catInfinity.{u} _⦋0⦌}
    (e : catInfinity.{u}.Edge x y) (hx : x = x') (hy : y = y') :
    edgeFunctor (e.ofEq hx hy) =
      eqToHom (congrArg (fun v ↦ (vertexEquiv v).1) hx.symm) ≫
        edgeFunctor e ≫ eqToHom (congrArg (fun v ↦ (vertexEquiv v).1) hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem edgeFunctor_edgeOfFunctor_aux {x y : catInfinity.{u} _⦋0⦌}
    (f : (vertexEquiv x).1 ⟶ (vertexEquiv y).1) :
    edgeFunctor
      (Edge.mk (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).val)
        (vertexEquiv.injective (by
          have hNat : catInfinity.{u}.δ 1
              (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).val) =
              SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
                ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).val) :=
            SSet.yonedaEquiv_naturality _ _
          exact (congrArg vertexEquiv hNat).trans
            ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).property.1))
        (vertexEquiv.injective (by
          have hNat : catInfinity.{u}.δ 0
              (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).val) =
              SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
                ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).val) :=
            SSet.yonedaEquiv_naturality _ _
          exact (congrArg vertexEquiv hNat).trans
            ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm f).property.2))) = f := by
  unfold edgeFunctor
  refine (congrArg (edgeEquiv (vertexEquiv x) (vertexEquiv y)) ?_).trans
    ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).apply_symm_apply f)
  exact Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv _)

theorem edgeFunctor_edgeOfFunctor {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    edgeFunctor (edgeOfFunctor f) =
      eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1) (vertexEquiv.apply_symm_apply C)) ≫
        f ≫ eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1)
          (vertexEquiv.apply_symm_apply D).symm) := by
  have hAux : ∀ (x y : catInfinity.{u} _⦋0⦌) (C' D' : SmallQuasicategory.{u})
      (hC : vertexEquiv x = C') (hD : vertexEquiv y = D')
      (hx : x = vertexEquiv.symm C') (hy : y = vertexEquiv.symm D')
      (g : C'.1 ⟶ D'.1),
      edgeFunctor ((edgeOfFunctor g).ofEq hx.symm hy.symm) =
        eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1) hC) ≫ g ≫
          eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1) hD.symm) := by
    rintro x y _ _ rfl rfl hx hy g
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact edgeFunctor_edgeOfFunctor_aux g
  have h := hAux (vertexEquiv.symm C) (vertexEquiv.symm D) C D
    (vertexEquiv.apply_symm_apply C) (vertexEquiv.apply_symm_apply D) rfl rfl f
  exact h

/-- The degenerate identity edge on a vertex of `catInfinity.{u}` corresponds to the identity
functor. -/
theorem edgeFunctor_id (v : catInfinity.{u} _⦋0⦌) :
    edgeFunctor (Edge.id v) = 𝟙 (vertexEquiv v).1 := by
  let C : SmallQuasicategory.{u} := vertexEquiv v
  let C' : catInfinitySimplicial.{u} := C
  apply (homPointEquiv C C).injective
  rw [homPointEquiv_id]
  apply (SSet.unitHomEquiv _).injective
  change (homVertexEquiv C C).symm (edgeFunctor (Edge.id v)) =
    SSet.unitHomEquiv _ (eId SSet.{u + 1} C)
  let cEdge : CoherentNerveEdge C' C' :=
    ⟨SSet.yonedaEquiv.symm (Edge.id v).edge,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
         exact congrArg vertexEquiv (Edge.id v).src_eq,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
         exact congrArg vertexEquiv (Edge.id v).tgt_eq⟩
  have hStep : (homVertexEquiv C C).symm (edgeFunctor (Edge.id v)) =
      coherentNerveEdgeEquiv C' C' cEdge := by
    unfold edgeFunctor edgeEquiv
    exact (homVertexEquiv C C).symm_apply_apply _
  rw [hStep, coherentNerveEdgeEquiv_apply]
  apply congrArg (SSet.unitHomEquiv _)
  unfold LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  let F : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋1⦌)
      catInfinitySimplicial.{u} :=
    SSet.yonedaEquiv cEdge.val
  have hF : F = cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1)) ≫ v := by
    dsimp only [F, cEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  let z0 : cosimplicialThickening.{u + 1}.obj ⦋0⦌ :=
    SimplicialThickening.mk (ULift.up (0 : Fin 1))
  have hSub : Subsingleton (SimplicialThickening.Path z0.as z0.as) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ _ ↦ by
      fin_cases i; exact (lt_irrefl _) h₀
  let : Subsingleton (SimplicialThickening.Path
      ((cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1))).obj
        coherentIntervalSource).as
      ((cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1))).obj
        coherentIntervalTarget).as) := hSub
  have hMapId : coherentIntervalPathIso.{u + 1}.hom ≫
      (cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1))).map
        coherentIntervalSource coherentIntervalTarget = eId SSet.{u + 1} z0 :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  have hComp : ∀ (G : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋1⦌)
        catInfinitySimplicial.{u})
      (h₀ : G.obj coherentIntervalSource = C') (h₁ : G.obj coherentIntervalTarget = C'),
      G = cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1)) ≫ v →
      coherentIntervalPathIso.{u + 1}.hom ≫
        (G.map coherentIntervalSource coherentIntervalTarget ≫
          eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u} ↦ a ⟶[SSet.{u + 1}] b) h₀ h₁)) =
      eId SSet.{u + 1} C' := by
    intro G h₀ h₁ hG
    subst hG
    have h1 : coherentIntervalPathIso.{u + 1}.hom ≫
        ((cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1)) ≫ v).map
          coherentIntervalSource coherentIntervalTarget) = eId SSet.{u + 1} (v.obj z0) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.map z0 z0) hMapId).trans (v.map_id z0))
    have h2 : coherentIntervalPathIso.{u + 1}.hom ≫
        (((cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 1)) ≫ v).map
          coherentIntervalSource coherentIntervalTarget) ≫
          eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u} ↦ a ⟶[SSet.{u + 1}] b) h₀ h₁)) =
        eId SSet.{u + 1} (v.obj z0) ≫
          eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{u} ↦ a ⟶[SSet.{u + 1}] b) h₀ h₁) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)
    have hEqToHom {a b : catInfinitySimplicial.{u}} (ha : a = b) (hb : a = b) :
        eId SSet.{u + 1} a ≫
          eqToHom (congrArg₂ (fun x y : catInfinitySimplicial.{u} ↦ x ⟶[SSet.{u + 1}] y) ha hb) =
        eId SSet.{u + 1} b := by
      subst ha
      simp
    exact h2.trans (hEqToHom h₀ h₁)
  exact hComp F ((coherentNerveEdge_source cEdge.val).symm.trans cEdge.property.1)
    ((coherentNerveEdge_target cEdge.val).symm.trans cEdge.property.2) hF

private theorem unitHomEquiv_curry'_eq_functionSpaceVertexEquiv {A B : SSet.{v}} (g : A ⟶ B) :
    SSet.unitHomEquiv ((ihom A).obj B) (curry' g) = functionSpaceVertexEquiv A B g :=
  rfl

private def uliftHoFunctor (X : SSet.{u}) :
    X.HomotopyCategory ⥤ ((SSet.uliftFunctor.{u + 1, u}).obj X).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.lift
    (fun (x : X _⦋0⦌) ↦ HomotopyCategory.mk (ULift.up x))
    (fun e ↦ HomotopyCategory.homMk
      (Edge.mk (ULift.up (Edge.ofTruncated e).edge)
        (congrArg ULift.up (Edge.ofTruncated e).src_eq)
        (congrArg ULift.up (Edge.ofTruncated e).tgt_eq)))
    (fun (x : X _⦋0⦌) ↦ HomotopyCategory.homMk_id (X := (SSet.uliftFunctor.{u + 1, u}).obj X)
      (ULift.up x))
    (fun {_ _ _ _ _ _} h ↦ HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (ULift.up (Edge.CompStruct.ofTruncated h).simplex)
        (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₂)
        (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₀)
        (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₁)))

private theorem isIso_homMk_funSpace_iff_areHomotopic {C D : SmallQuasicategory.{u}}
    (f g : C.1 ⟶ D.1) :
    (∃ e : Edge (SSet.unitHomEquiv (funSpace C D) (curry' (liftMap f)))
        (SSet.unitHomEquiv (funSpace C D) (curry' (liftMap g))),
      IsIso (HomotopyCategory.homMk e)) ↔ AreHomotopic f g := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have hLift : (∃ e : Edge (SSet.unitHomEquiv (funSpace C D) (curry' (liftMap f)))
        (SSet.unitHomEquiv (funSpace C D) (curry' (liftMap g))),
      IsIso (HomotopyCategory.homMk e)) ↔ AreHomotopic (liftMap f) (liftMap g) := by
    rw [unitHomEquiv_curry'_eq_functionSpaceVertexEquiv (liftMap f),
      unitHomEquiv_curry'_eq_functionSpaceVertexEquiv (liftMap g),
      areHomotopic_iff_nonempty_iso]
    constructor
    · rintro ⟨e, he⟩
      let : IsIso (HomotopyCategory.homMk e) := he
      exact ⟨asIso (HomotopyCategory.homMk e)⟩
    · rintro ⟨iso⟩
      obtain ⟨e, he⟩ := homMk_surjective_of_quasicategory iso.hom
      exact ⟨e, by rw [he]; infer_instance⟩
  refine hLift.trans ⟨areHomotopic_of_uliftFunctor_map, fun h ↦ ?_⟩
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  let φ := simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  let iso' := (SSet.mapHomotopyCategory φ).mapIso
    ((uliftHoFunctor ((ihom C.1).obj D.1)).mapIso iso)
  refine (areHomotopic_iff_nonempty_iso (liftMap f) (liftMap g)).2 ⟨?_⟩
  have hObj (k : C.1 ⟶ D.1) :
      (SSet.mapHomotopyCategory φ).obj
          ((uliftHoFunctor ((ihom C.1).obj D.1)).obj
            (HomotopyCategory.mk (functionSpaceVertexEquiv C.1 D.1 k))) =
        HomotopyCategory.mk (functionSpaceVertexEquiv (catInfinity.lift C) (catInfinity.lift D)
          (liftMap k)) := by
    change HomotopyCategory.mk (φ.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv C.1 D.1 k))) = _
    exact congrArg HomotopyCategory.mk (simplicialULiftExpComparison_vertex k)
  exact eqToIso (hObj f).symm ≪≫ iso' ≪≫ eqToIso (hObj g)

/-! Construct a 2-simplex boundary `∂Δ[2] ⟶ X` directly from three compatible edges. -/

private def boundary2Lift {n : SimplexCategory} (α : n ⟶ ⦋2⦌) (i : Fin 3)
    (hi : ∀ k : Fin (n.len + 1), α.toOrderHom k ≠ i) : n ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ match i with
      | ⟨0, _⟩ => if α.toOrderHom k = 1 then 0 else 1
      | ⟨1, _⟩ => if α.toOrderHom k = 0 then 0 else 1
      | ⟨2, _⟩ => if α.toOrderHom k = 0 then 0 else 1,
    fun a b hab ↦ by
      have hle := α.toOrderHom.monotone hab
      have ha := hi a; have hb := hi b
      dsimp only
      generalize hαa : α.toOrderHom a = va at hle ha ⊢
      generalize hαb : α.toOrderHom b = vb at hle hb ⊢
      fin_cases i <;> fin_cases va <;> fin_cases vb <;> simp_all⟩

private theorem boundary2Lift_comp_δ {n : SimplexCategory} (α : n ⟶ ⦋2⦌) (i : Fin 3)
    (hi : ∀ k : Fin (n.len + 1), α.toOrderHom k ≠ i) :
    boundary2Lift α i hi ≫ SimplexCategory.δ i = α := by
  apply SimplexCategory.Hom.ext
  ext k
  have hk := hi k
  fin_cases i
  · change (Fin.succAbove (0 : Fin 3) (if α.toOrderHom k = 1 then 0 else 1) : ℕ) = (α.toOrderHom k : ℕ)
    generalize α.toOrderHom k = v at hk ⊢
    fin_cases v <;> (try exact False.elim (hk rfl)) <;> decide
  · change (Fin.succAbove (1 : Fin 3) (if α.toOrderHom k = 0 then 0 else 1) : ℕ) = (α.toOrderHom k : ℕ)
    generalize α.toOrderHom k = v at hk ⊢
    fin_cases v <;> (try exact False.elim (hk rfl)) <;> decide
  · change (Fin.succAbove (2 : Fin 3) (if α.toOrderHom k = 0 then 0 else 1) : ℕ) = (α.toOrderHom k : ℕ)
    generalize α.toOrderHom k = v at hk ⊢
    fin_cases v <;> (try exact False.elim (hk rfl)) <;> decide

private def triangleFace {X : SSet.{v}} {x y z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₃ : X.Edge x z) (i : Fin 3) : X _⦋1⦌ :=
  if i = 0 then e₂.edge else if i = 1 then e₃.edge else e₁.edge

private def triangleVertex {X : SSet.{v}} (x y z : X _⦋0⦌) (i : Fin 3) : X _⦋0⦌ :=
  if i = 0 then x else if i = 1 then y else z

private theorem boundary2_face_val {X : SSet.{v}} {x y z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₃ : X.Edge x z)
    {n : SimplexCategory} (α : n ⟶ ⦋2⦌)
    (i j : Fin 3) (hi : ∀ k, α.toOrderHom k ≠ i) (hj : ∀ k, α.toOrderHom k ≠ j) :
    X.map (boundary2Lift α i hi).op (triangleFace e₁ e₂ e₃ i) =
      X.map (boundary2Lift α j hj).op (triangleFace e₁ e₂ e₃ j) := by
  by_cases hij : i = j
  · subst hij
    have hLift : boundary2Lift α i hi = boundary2Lift α i hj := by ext k; rfl
    rw [hLift]
  · let c₀ : n ⟶ ⦋0⦌ := SimplexCategory.Hom.mk ⟨fun _ ↦ (0 : Fin 1), fun _ _ _ ↦ le_rfl⟩
    have hConst (u : Fin 3) (hu : ∀ k, α.toOrderHom k = u) (l : Fin 3)
        (hl : ∀ k, α.toOrderHom k ≠ l) :
        X.map (boundary2Lift α l hl).op (triangleFace e₁ e₂ e₃ l) =
          X.map c₀.op (triangleVertex x y z u) := by
      have hFact (d : Fin 2) (hd : ∀ k, (boundary2Lift α l hl).toOrderHom k = d) :
          boundary2Lift α l hl = c₀ ≫ SimplexCategory.δ d.rev := by
        apply SimplexCategory.Hom.ext; ext k
        rw [hd k]
        fin_cases d <;> rfl
      fin_cases l <;> fin_cases u
      · exact False.elim (hl ⟨0, Nat.zero_lt_succ _⟩ (hu _))
      · rw [hFact 0 (fun k ↦ by change (if α.toOrderHom k = 1 then 0 else 1) = 0; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₂.src_eq
      · rw [hFact 1 (fun k ↦ by change (if α.toOrderHom k = 1 then 0 else 1) = 1; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₂.tgt_eq
      · rw [hFact 0 (fun k ↦ by change (if α.toOrderHom k = 0 then 0 else 1) = 0; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₃.src_eq
      · exact False.elim (hl ⟨0, Nat.zero_lt_succ _⟩ (hu _))
      · rw [hFact 1 (fun k ↦ by change (if α.toOrderHom k = 0 then 0 else 1) = 1; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₃.tgt_eq
      · rw [hFact 0 (fun k ↦ by change (if α.toOrderHom k = 0 then 0 else 1) = 0; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₁.src_eq
      · rw [hFact 1 (fun k ↦ by change (if α.toOrderHom k = 0 then 0 else 1) = 1; rw [hu k]; rfl),
          op_comp, sset_map_comp_apply]
        exact congrArg (X.map c₀.op) e₁.tgt_eq
      · exact False.elim (hl ⟨0, Nat.zero_lt_succ _⟩ (hu _))
    have hExist : ∃ u : Fin 3, ∀ k, α.toOrderHom k = u := by
      fin_cases i <;> fin_cases j
      all_goals try exact False.elim (hij rfl)
      · exact ⟨2, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
      · exact ⟨1, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
      · exact ⟨2, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
      · exact ⟨0, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
      · exact ⟨1, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
      · exact ⟨0, fun k ↦ by
          have h1 := hi k; have h2 := hj k
          generalize α.toOrderHom k = v at h1 h2; fin_cases v <;> simp_all⟩
    obtain ⟨u, hu⟩ := hExist
    exact (hConst u hu i hi).trans (hConst u hu j hj).symm

private def boundaryOfEdges {X : SSet.{v}} {x y z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₃ : X.Edge x z) :
    (∂Δ[2] : SSet.{v}) ⟶ X where
  app n := ↾fun s ↦
    let α : n.unop ⟶ ⦋2⦌ := stdSimplex.objEquiv s.1
    have hEx : ∃ i : Fin 3, ∀ k : Fin (n.unop.len + 1), α.toOrderHom k ≠ i := by
      have hs := s.2
      rw [mem_boundary_iff_notMem_range] at hs
      obtain ⟨i, hi⟩ := hs
      exact ⟨i, fun k hk ↦ hi ⟨k, hk⟩⟩
    let i := hEx.choose
    X.map (boundary2Lift α i hEx.choose_spec).op (triangleFace e₁ e₂ e₃ i)
  naturality {m n} f := by
    ext s
    let α : m.unop ⟶ ⦋2⦌ := stdSimplex.objEquiv s.1
    let β : n.unop ⟶ ⦋2⦌ := stdSimplex.objEquiv ((∂Δ[2] : SSet.{v}).map f s).1
    have hβ : β = f.unop ≫ α := by ext k; rfl
    have hExM : ∃ i : Fin 3, ∀ k, α.toOrderHom k ≠ i := by
      have hs := s.2; rw [mem_boundary_iff_notMem_range] at hs
      obtain ⟨i, hi⟩ := hs; exact ⟨i, fun k hk ↦ hi ⟨k, hk⟩⟩
    have hExN : ∃ j : Fin 3, ∀ k, β.toOrderHom k ≠ j := by
      have hs := ((∂Δ[2] : SSet.{v}).map f s).2; rw [mem_boundary_iff_notMem_range] at hs
      obtain ⟨j, hj⟩ := hs; exact ⟨j, fun k hk ↦ hj ⟨k, hk⟩⟩
    let i := hExM.choose
    let hi := hExM.choose_spec
    let j := hExN.choose
    let hj := hExN.choose_spec
    have hiβ : ∀ k, β.toOrderHom k ≠ i := fun k ↦ by
      rw [hβ]; exact hi (f.unop.toOrderHom k)
    change X.map (boundary2Lift β j hj).op (triangleFace e₁ e₂ e₃ j) =
      X.map f.unop.op (X.map (boundary2Lift α i hi).op (triangleFace e₁ e₂ e₃ i))
    rw [← sset_map_comp_apply, ← op_comp]
    have hLift : f.unop ≫ boundary2Lift α i hi = boundary2Lift β i hiβ := by
      ext k
      have := congrArg (fun g : n.unop ⟶ ⦋2⦌ ↦ g.toOrderHom k)
        ((Category.assoc f.unop (boundary2Lift α i hi) (SimplexCategory.δ i)).trans
          ((congrArg (f.unop ≫ ·) (boundary2Lift_comp_δ α i hi)).trans
            (hβ.symm.trans (boundary2Lift_comp_δ β i hiβ).symm)))
      exact congrArg Fin.val (Fin.succAbove_right_injective this)
    rw [hLift]
    exact boundary2_face_val e₁ e₂ e₃ β j i hj hiβ

private theorem boundaryOfEdges_face {X : SSet.{v}} {x y z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₃ : X.Edge x z) (i : Fin 3) :
    boundary.ι i ≫ boundaryOfEdges e₁ e₂ e₃ =
      SSet.yonedaEquiv.symm (triangleFace e₁ e₂ e₃ i) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  let s : (∂Δ[2] : SSet.{v}) _⦋1⦌ := (boundary.ι i).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hα : stdSimplex.objEquiv s.1 = SimplexCategory.δ i := by ext k; rfl
  have hi : ∀ k : Fin 2, (stdSimplex.objEquiv s.1).toOrderHom k ≠ i := by
    rw [hα]; exact fun k ↦ Fin.succAbove_ne i k
  have hEx : ∃ j : Fin 3, ∀ k, (stdSimplex.objEquiv s.1).toOrderHom k ≠ j := ⟨i, hi⟩
  change X.map (boundary2Lift (stdSimplex.objEquiv s.1) hEx.choose hEx.choose_spec).op
      (triangleFace e₁ e₂ e₃ hEx.choose) = triangleFace e₁ e₂ e₃ i
  rw [boundary2_face_val e₁ e₂ e₃ (stdSimplex.objEquiv s.1) hEx.choose i hEx.choose_spec hi]
  have hId : boundary2Lift (stdSimplex.objEquiv s.1) i hi = 𝟙 ⦋1⦌ := by
    ext k
    have := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ g.toOrderHom k)
      ((boundary2Lift_comp_δ (stdSimplex.objEquiv s.1) i hi).trans hα)
    exact congrArg Fin.val (Fin.succAbove_right_injective this)
  rw [hId, op_id, sset_map_id_apply]

private theorem exists_compStruct_iff_areHomotopic {x y z : catInfinity.{u} _⦋0⦌}
    (e₁ : catInfinity.{u}.Edge x y) (e₂ : catInfinity.{u}.Edge y z)
    (e₃ : catInfinity.{u}.Edge x z) :
    Nonempty (Edge.CompStruct e₁ e₂ e₃) ↔
      AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂) := by
  let b := boundaryOfEdges e₁ e₂ e₃
  have hFace (i : Fin 3) : boundary.ι i ≫ b =
      SSet.yonedaEquiv.symm (triangleFace e₁ e₂ e₃ i) :=
    boundaryOfEdges_face e₁ e₂ e₃ i
  have hSymm {a b' : catInfinity.{u} _⦋0⦌} (e : catInfinity.{u}.Edge a b') :
      SSet.yonedaEquiv.symm e.edge =
        ((edgeEquiv (vertexEquiv a) (vertexEquiv b')).symm (edgeFunctor e)).val := by
    unfold edgeFunctor
    rw [Equiv.symm_apply_apply]
  have hf : boundary.ι 2 ≫ b =
      ((edgeEquiv (vertexEquiv x) (vertexEquiv y)).symm (edgeFunctor e₁)).val :=
    (hFace 2).trans (hSymm e₁)
  have hg : boundary.ι 0 ≫ b =
      ((edgeEquiv (vertexEquiv y) (vertexEquiv z)).symm (edgeFunctor e₂)).val :=
    (hFace 0).trans (hSymm e₂)
  have hh : boundary.ι 1 ≫ b =
      ((edgeEquiv (vertexEquiv x) (vertexEquiv z)).symm (edgeFunctor e₃)).val :=
    (hFace 1).trans (hSymm e₃)
  have hFill : Nonempty (Edge.CompStruct e₁ e₂ e₃) ↔
      ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}, (boundary 2).ι ≫ σ = b := by
    constructor
    · rintro ⟨t⟩
      refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_⟩
      apply boundary.hom_ext
      intro i
      rw [← Category.assoc, boundary.ι_ι, hFace i]
      fin_cases i
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (SSet.yonedaEquiv_naturality _ _).symm.trans ((congrArg (catInfinity.{u}.δ 0)
          (Equiv.apply_symm_apply _ _)).trans t.d₀)
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (SSet.yonedaEquiv_naturality _ _).symm.trans ((congrArg (catInfinity.{u}.δ 1)
          (Equiv.apply_symm_apply _ _)).trans t.d₁)
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (SSet.yonedaEquiv_naturality _ _).symm.trans ((congrArg (catInfinity.{u}.δ 2)
          (Equiv.apply_symm_apply _ _)).trans t.d₂)
    · rintro ⟨σ, hσ⟩
      refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_⟩
      · have h2 := congrArg SSet.yonedaEquiv
          ((Category.assoc (boundary.ι (2 : Fin 3)) (boundary 2).ι σ).trans
            ((congrArg (boundary.ι (2 : Fin 3) ≫ ·) hσ).trans (hFace 2)))
        rw [boundary.ι_ι, Equiv.apply_symm_apply] at h2
        exact (SSet.yonedaEquiv_naturality _ _).trans h2
      · have h0 := congrArg SSet.yonedaEquiv
          ((Category.assoc (boundary.ι (0 : Fin 3)) (boundary 2).ι σ).trans
            ((congrArg (boundary.ι (0 : Fin 3) ≫ ·) hσ).trans (hFace 0)))
        rw [boundary.ι_ι, Equiv.apply_symm_apply] at h0
        exact (SSet.yonedaEquiv_naturality _ _).trans h0
      · have h1 := congrArg SSet.yonedaEquiv
          ((Category.assoc (boundary.ι (1 : Fin 3)) (boundary 2).ι σ).trans
            ((congrArg (boundary.ι (1 : Fin 3) ≫ ·) hσ).trans (hFace 1)))
        rw [boundary.ι_ι, Equiv.apply_symm_apply] at h1
        exact (SSet.yonedaEquiv_naturality _ _).trans h1
  exact hFill.trans ((exists_twoSimplex_iff b hf hg hh).trans
    (isIso_homMk_funSpace_iff_areHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂)))

/-- A 2-simplex in `catInfinity.{u}` witnesses a homotopy between its long edge and the composite
of its short edges. -/
theorem areHomotopic_of_compStruct {x y z : catInfinity.{u} _⦋0⦌}
    {e₁ : catInfinity.{u}.Edge x y} {e₂ : catInfinity.{u}.Edge y z}
    {e₃ : catInfinity.{u}.Edge x z} (h : Edge.CompStruct e₁ e₂ e₃) :
    AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂) :=
  (exists_compStruct_iff_areHomotopic e₁ e₂ e₃).1 ⟨h⟩

/-- A homotopy `edgeFunctor e₃ ~ edgeFunctor e₁ ≫ edgeFunctor e₂` lifts to a 2-simplex in
`catInfinity.{u}`. -/
theorem exists_compStruct_of_areHomotopic {x y z : catInfinity.{u} _⦋0⦌}
    (e₁ : catInfinity.{u}.Edge x y) (e₂ : catInfinity.{u}.Edge y z)
    (e₃ : catInfinity.{u}.Edge x z)
    (h : AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂)) :
    Nonempty (Edge.CompStruct e₁ e₂ e₃) :=
  (exists_compStruct_iff_areHomotopic e₁ e₂ e₃).2 h

/-- Two edges of `catInfinity.{u}` represent the same morphism in `catInfinity.{u}.HomotopyCategory`
if and only if their corresponding functors are homotopic. -/
theorem homMk_eq_iff_areHomotopic {x y : catInfinity.{u} _⦋0⦌}
    (e₁ e₂ : catInfinity.{u}.Edge x y) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ ↔
      AreHomotopic (edgeFunctor e₁) (edgeFunctor e₂) := by
  constructor
  · intro h
    obtain ⟨t⟩ := exists_leftHomotopy_of_homMk_eq h
    have ht := areHomotopic_of_compStruct t
    rw [edgeFunctor_id, Category.comp_id] at ht
    exact ht.symm
  · intro h
    have h' : AreHomotopic (edgeFunctor e₂) (edgeFunctor e₁ ≫ edgeFunctor (Edge.id y)) := by
      rw [edgeFunctor_id, Category.comp_id]
      exact h.symm
    obtain ⟨t⟩ := exists_compStruct_of_areHomotopic e₁ (Edge.id y) e₂ h'
    rw [← HomotopyCategory.homMk_comp_homMk t, HomotopyCategory.homMk_id, Category.comp_id]

/-- Composition of edges in `catInfinity.{u}.HomotopyCategory` corresponds to composition of
functors up to homotopy. -/
theorem homMk_comp_eq_iff_areHomotopic {x y z : catInfinity.{u} _⦋0⦌}
    (e₁ : catInfinity.{u}.Edge x y) (e₂ : catInfinity.{u}.Edge y z)
    (e₃ : catInfinity.{u}.Edge x z) :
    HomotopyCategory.homMk e₁ ≫ HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₃ ↔
      AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂) := by
  constructor
  · intro h
    obtain ⟨t⟩ := exists_compStruct_of_homMk_comp h
    exact areHomotopic_of_compStruct t
  · intro h
    obtain ⟨t⟩ := exists_compStruct_of_areHomotopic e₁ e₂ e₃ h
    exact HomotopyCategory.homMk_comp_homMk t

/-- An edge of `catInfinity.{u}` is an isomorphism in `catInfinity.{u}.HomotopyCategory` if and
only if its corresponding functor is a categorical equivalence. -/
theorem isIso_homMk_iff_categoricalEquivalences {x y : catInfinity.{u} _⦋0⦌}
    (e : catInfinity.{u}.Edge x y) :
    IsIso (HomotopyCategory.homMk e) ↔ SSet.categoricalEquivalences (edgeFunctor e) := by
  let : (vertexEquiv x).1.Quasicategory := (vertexEquiv x).2
  let : (vertexEquiv y).1.Quasicategory := (vertexEquiv y).2
  rw [SSet.categoricalEquivalences_iff_exists_inverse]
  constructor
  · intro hIso
    let invHom := inv (HomotopyCategory.homMk e)
    obtain ⟨e', he'⟩ := homMk_surjective_of_quasicategory invHom
    have h1 : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e' =
        HomotopyCategory.homMk (Edge.id x) := by
      rw [he', HomotopyCategory.homMk_id]; exact IsIso.hom_inv_id _
    have h2 : HomotopyCategory.homMk e' ≫ HomotopyCategory.homMk e =
        HomotopyCategory.homMk (Edge.id y) := by
      rw [he', HomotopyCategory.homMk_id]; exact IsIso.inv_hom_id _
    have ha1 := (homMk_comp_eq_iff_areHomotopic e e' (Edge.id x)).1 h1
    have ha2 := (homMk_comp_eq_iff_areHomotopic e' e (Edge.id y)).1 h2
    rw [edgeFunctor_id] at ha1 ha2
    exact ⟨edgeFunctor e',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha1.symm,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha2.symm⟩
  · rintro ⟨g, hfg, hgf⟩
    let e' : catInfinity.{u}.Edge y x :=
      Edge.mk (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).val)
        (vertexEquiv.injective (by
          have hNat : catInfinity.{u}.δ 1
              (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).val) =
              SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
                ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).val) :=
            SSet.yonedaEquiv_naturality _ _
          exact (congrArg vertexEquiv hNat).trans
            ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).property.1))
        (vertexEquiv.injective (by
          have hNat : catInfinity.{u}.δ 0
              (SSet.yonedaEquiv ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).val) =
              SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
                ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).val) :=
            SSet.yonedaEquiv_naturality _ _
          exact (congrArg vertexEquiv hNat).trans
            ((edgeEquiv (vertexEquiv y) (vertexEquiv x)).symm g).property.2))
    have he' : edgeFunctor e' = g := edgeFunctor_edgeOfFunctor_aux g
    have ha1 : AreHomotopic (edgeFunctor (Edge.id x)) (edgeFunctor e ≫ edgeFunctor e') := by
      rw [edgeFunctor_id, he']
      exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg).symm
    have ha2 : AreHomotopic (edgeFunctor (Edge.id y)) (edgeFunctor e' ≫ edgeFunctor e) := by
      rw [edgeFunctor_id, he']
      exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf).symm
    have h1 := (homMk_comp_eq_iff_areHomotopic e e' (Edge.id x)).2 ha1
    have h2 := (homMk_comp_eq_iff_areHomotopic e' e (Edge.id y)).2 ha2
    rw [HomotopyCategory.homMk_id] at h1 h2
    exact ⟨⟨HomotopyCategory.homMk e', h1, h2⟩⟩

end catInfinity

/-! ### Section 2: General subcategories of `Cat_∞` -/

section CatInfinitySubcategory

private def edgeOfOrdinalArrow {n : SimplexCategory} {a b : Fin (n.len + 1)} (f : a ⟶ b) :
    ⦋1⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then a else b, fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact leOfHom f
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · exact le_rfl⟩

private theorem nerve_map_edgeOfOrdinalArrow' {A : Type u} [Category.{u} A]
    {n : SimplexCategoryᵒᵖ} (σ : (nerve A).obj n) {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) :
    (nerve A).map (edgeOfOrdinalArrow f).op σ = ComposableArrows.mk₁ (σ.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  let F : Fin 2 ⥤ Fin (n.unop.len + 1) :=
    (SimplexCategory.toCat.map (edgeOfOrdinalArrow f)).toFunctor
  have h : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f :=
    Subsingleton.elim _ _
  change σ.map (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
    𝟙 (σ.obj a) ≫ σ.map f ≫ 𝟙 (σ.obj b)
  simp only [h, Category.id_comp, Category.comp_id]
  rfl

private theorem nerveUnit_edge_eq {C : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : C.obj n)
    (θ : ⦋1⦌ ⟶ n.unop) :
    (nerve C.HomotopyCategory).map θ.op ((nerveAdjunction.unit.app C).app n x) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' (C.map θ.op x))) := by
  have hNat := NatTrans.naturality_apply (nerveAdjunction.unit.app C) θ.op x
  exact hNat.symm.trans (nerveAdjunction_unit_edge (C.map θ.op x))

private theorem nerveUnit_obj_eq {C : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : C.obj n)
    (i : ⦋0⦌ ⟶ n.unop) :
    ((nerveAdjunction.unit.app C).app n x).obj (i.toOrderHom 0) =
      HomotopyCategory.mk (C.map i.op x) := by
  let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.σ (0 : Fin 1) ≫ i
  have hEdge := nerveUnit_edge_eq x θ
  have h0 := congrArg (fun τ : ComposableArrows C.HomotopyCategory 1 ↦ τ.obj 0) hEdge
  have hSrc : C.δ 1 (C.map θ.op x) = C.map i.op x := by
    dsimp only [θ]
    rw [op_comp, sset_map_comp_apply]
    exact (Edge.id (C.map i.op x)).src_eq
  exact h0.trans (congrArg HomotopyCategory.mk hSrc)

/-- Specification of a subcategory of `catInfinity.{u}`: an object predicate on
`SmallQuasicategory.{u}` and a homotopy-invariant, multiplicative predicate on functors. -/
structure CatInfinitySubcategorySpec where
  /-- Predicate selecting the objects of the subcategory. -/
  obj : SmallQuasicategory.{u} → Prop
  /-- Predicate selecting the morphisms of the subcategory. -/
  hom : ∀ {C D : SmallQuasicategory.{u}}, (C.1 ⟶ D.1) → Prop
  /-- The morphism predicate is invariant under homotopy of functors. -/
  hom_of_areHomotopic : ∀ {C D : SmallQuasicategory.{u}} {f g : C.1 ⟶ D.1},
    AreHomotopic f g → hom f → hom g
  /-- Identity functors of selected objects belong to the subcategory. -/
  hom_id : ∀ C : SmallQuasicategory.{u}, obj C → hom (𝟙 C.1)
  /-- Selected morphisms between selected objects are closed under composition. -/
  hom_comp : ∀ {C D E : SmallQuasicategory.{u}} {f : C.1 ⟶ D.1} {g : D.1 ⟶ E.1},
    obj C → obj D → obj E → hom f → hom g → hom (f ≫ g)

/-- The ordinary subcategory of `catInfinity.{u}.HomotopyCategory` determined by `S`. -/
structure CatInfinityHomotopySubcategory (S : CatInfinitySubcategorySpec.{u}) where
  obj : catInfinity.{u}.HomotopyCategory
  prop : S.obj (catInfinity.vertexEquiv (HomotopyCategory.objEquiv obj))

namespace CatInfinityHomotopySubcategory

variable (S : CatInfinitySubcategorySpec.{u})

/-- A morphism in `catInfinity.{u}.HomotopyCategory` belongs to the subcategory if its representing
functor(s) satisfy `S.hom`. -/
def HomProp {a b : catInfinity.{u}.HomotopyCategory} (m : a ⟶ b) : Prop :=
  ∃ e : catInfinity.{u}.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
    HomotopyCategory.homMk e = m ∧ S.hom (catInfinity.edgeFunctor e)

theorem homProp_iff_forall {x y : catInfinity.{u} _⦋0⦌} (e : catInfinity.{u}.Edge x y) :
    HomProp S (HomotopyCategory.homMk e) ↔ S.hom (catInfinity.edgeFunctor e) := by
  constructor
  · rintro ⟨e', he', hQ⟩
    have hHom := (catInfinity.homMk_eq_iff_areHomotopic e' e).1 he'
    exact S.hom_of_areHomotopic hHom hQ
  · intro hQ
    exact ⟨e, rfl, hQ⟩

instance category : Category.{u + 1} (CatInfinityHomotopySubcategory S) where
  Hom a b := { m : a.obj ⟶ b.obj // HomProp S m }
  id a := ⟨𝟙 a.obj, by
    refine ⟨Edge.id (HomotopyCategory.objEquiv a.obj), ?_, ?_⟩
    · rw [HomotopyCategory.homMk_id]; rfl
    · rw [catInfinity.edgeFunctor_id]; exact S.hom_id _ a.prop⟩
  comp {a b c} m₁ m₂ := ⟨m₁.1 ≫ m₂.1, by
    obtain ⟨e₁, he₁, hQ₁⟩ := m₁.2
    obtain ⟨e₂, he₂, hQ₂⟩ := m₂.2
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    let e₃ := Edge.ofTruncated p
    have ht := Edge.CompStruct.ofTruncated hp
    refine ⟨e₃, (HomotopyCategory.homMk_comp_homMk ht).symm.trans (congrArg₂ (· ≫ ·) he₁ he₂), ?_⟩
    have hHom := catInfinity.areHomotopic_of_compStruct ht
    exact S.hom_of_areHomotopic hHom.symm (S.hom_comp a.prop b.prop c.prop hQ₁ hQ₂)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The faithful, object-injective inclusion functor into `catInfinity.{u}.HomotopyCategory`. -/
def inclusion : CatInfinityHomotopySubcategory S ⥤ catInfinity.{u}.HomotopyCategory where
  obj a := a.obj
  map m := m.1
  map_id _ := rfl
  map_comp _ _ := rfl

theorem inclusion_obj_injective : Function.Injective (inclusion S).obj := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [inclusion] at h
  subst h
  rfl

instance inclusion_faithful : (inclusion S).Faithful :=
  ⟨fun h ↦ Subtype.ext h⟩

end CatInfinityHomotopySubcategory

/-- The HTT §1.2.11 subcategory of `catInfinity.{u}` associated to `S`. -/
def catInfinitySubcategoryOfSpec (S : CatInfinitySubcategorySpec.{u}) : (catInfinity.{u}).Subcomplex :=
  homotopySubcategory (CatInfinityHomotopySubcategory.inclusion S)

theorem innerFibration_catInfinitySubcategoryOfSpec_ι (S : CatInfinitySubcategorySpec.{u}) :
    InnerFibration (catInfinitySubcategoryOfSpec S).ι :=
  innerFibration_homotopySubcategory_ι (CatInfinityHomotopySubcategory.inclusion S)
    (CatInfinityHomotopySubcategory.inclusion_obj_injective S)

theorem quasicategory_catInfinitySubcategoryOfSpec (S : CatInfinitySubcategorySpec.{u}) :
    (catInfinitySubcategoryOfSpec S : SSet.{u + 1}).Quasicategory :=
  let := innerFibration_catInfinitySubcategoryOfSpec_ι S
  quasicategory_of_innerFibration (catInfinitySubcategoryOfSpec S).ι

private theorem homProp_of_eqToHom (S : CatInfinitySubcategorySpec.{u})
    {a b a' b' : catInfinity.{u}.HomotopyCategory} (ha : a = a') (hb : b = b')
    {m : a ⟶ b} {m' : a' ⟶ b'} (h : m = eqToHom ha ≫ m' ≫ eqToHom hb.symm) :
    CatInfinityHomotopySubcategory.HomProp S m ↔ CatInfinityHomotopySubcategory.HomProp S m' := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  exact Iff.rfl

/-- An `n`-simplex of `catInfinity.{u}` lies in `catInfinitySubcategoryOfSpec S` if and only if every
vertex satisfies `S.obj` and every edge represents a functor satisfying `S.hom`. -/
theorem mem_catInfinitySubcategoryOfSpec_iff (S : CatInfinitySubcategorySpec.{u})
    {n : SimplexCategoryᵒᵖ} (σ : (catInfinity.{u}).obj n) :
    σ ∈ (catInfinitySubcategoryOfSpec S).obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop, S.obj (catInfinity.vertexEquiv (catInfinity.{u}.map i.op σ))) ∧
      (∀ θ : ⦋1⦌ ⟶ n.unop, S.hom (catInfinity.edgeFunctor (Edge.mk' (catInfinity.{u}.map θ.op σ)))) := by
  let incl := CatInfinityHomotopySubcategory.inclusion S
  change (nerveAdjunction.unit.app catInfinity.{u}).app n σ ∈
    (Subcomplex.range (nerveMap incl)).obj n ↔ _
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hObj : (r.obj (i.toOrderHom 0)).obj = HomotopyCategory.mk (catInfinity.{u}.map i.op σ) :=
        (congrArg (fun τ : ComposableArrows catInfinity.{u}.HomotopyCategory n.unop.len ↦
          τ.obj (i.toOrderHom 0)) hr).trans (nerveUnit_obj_eq σ i)
      have hp := (r.obj (i.toOrderHom 0)).prop
      rwa [hObj] at hp
    · have hEdge : (nerveMap incl).app (op ⦋1⦌) ((nerve _).map θ.op r) =
          ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' (catInfinity.{u}.map θ.op σ))) := by
        rw [NatTrans.naturality_apply, hr]
        exact nerveUnit_edge_eq σ θ
      let r₁ : ComposableArrows (CatInfinityHomotopySubcategory S) 1 := (nerve _).map θ.op r
      have hCon := CategoryTheory.Functor.congr_hom hEdge (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hSrc : (r₁.obj 0).obj =
          HomotopyCategory.mk (catInfinity.{u}.δ 1 (catInfinity.{u}.map θ.op σ)) :=
        congrArg (fun τ : ComposableArrows _ 1 ↦ τ.obj 0) hEdge
      have hTgt : (r₁.obj 1).obj =
          HomotopyCategory.mk (catInfinity.{u}.δ 0 (catInfinity.{u}.map θ.op σ)) :=
        congrArg (fun τ : ComposableArrows _ 1 ↦ τ.obj 1) hEdge
      change (r₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).1 = _ at hCon
      have hHom : (r₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).1 =
          eqToHom hSrc ≫ HomotopyCategory.homMk (Edge.mk' (catInfinity.{u}.map θ.op σ)) ≫
            eqToHom hTgt.symm := hCon
      exact (CatInfinityHomotopySubcategory.homProp_iff_forall S _).1
        ((homProp_of_eqToHom S hSrc hTgt hHom).1 (r₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).2)
  · rintro ⟨hV, hE⟩
    let τ := (nerveAdjunction.unit.app catInfinity.{u}).app n σ
    have hV' (k : Fin (n.unop.len + 1)) :
        S.obj (catInfinity.vertexEquiv (HomotopyCategory.objEquiv (τ.obj k))) := by
      let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.Hom.mk ⟨fun _ ↦ k, fun _ _ _ ↦ le_rfl⟩
      have hObj : τ.obj k = HomotopyCategory.mk (catInfinity.{u}.map i.op σ) :=
        nerveUnit_obj_eq σ i
      rw [hObj]
      exact hV i
    have hM {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) :
        CatInfinityHomotopySubcategory.HomProp S (τ.map f) := by
      let θ : ⦋1⦌ ⟶ n.unop := edgeOfOrdinalArrow f
      have h1 := nerveUnit_edge_eq σ θ
      have h2 := nerve_map_edgeOfOrdinalArrow' τ f
      have hEq : ComposableArrows.mk₁ (τ.map f) =
          ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' (catInfinity.{u}.map θ.op σ))) :=
        h2.symm.trans h1
      have hCon := CategoryTheory.Functor.congr_hom hEq (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hSrc : τ.obj a = HomotopyCategory.mk (catInfinity.{u}.δ 1 (catInfinity.{u}.map θ.op σ)) :=
        congrArg (fun ρ : ComposableArrows _ 1 ↦ ρ.obj 0) hEq
      have hTgt : τ.obj b = HomotopyCategory.mk (catInfinity.{u}.δ 0 (catInfinity.{u}.map θ.op σ)) :=
        congrArg (fun ρ : ComposableArrows _ 1 ↦ ρ.obj 1) hEq
      have hHom : τ.map f = eqToHom hSrc ≫
          HomotopyCategory.homMk (Edge.mk' (catInfinity.{u}.map θ.op σ)) ≫ eqToHom hTgt.symm :=
        hCon
      exact (homProp_of_eqToHom S hSrc hTgt hHom).2
        ((CatInfinityHomotopySubcategory.homProp_iff_forall S _).2 (hE θ))
    let r : ComposableArrows (CatInfinityHomotopySubcategory S) n.unop.len :=
      { obj := fun k ↦ ⟨τ.obj k, hV' k⟩
        map := fun f ↦ ⟨τ.map f, hM f⟩
        map_id := fun k ↦ Subtype.ext (τ.map_id k)
        map_comp := fun f g ↦ Subtype.ext (τ.map_comp f g) }
    refine ⟨r, ?_⟩
    change r ⋙ incl = τ
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
    change τ.map f = eqToHom rfl ≫ τ.map f ≫ eqToHom rfl
    simp

private theorem hom_of_edge_ofEq (S : CatInfinitySubcategorySpec.{u})
    {x y x' y' : catInfinity.{u} _⦋0⦌} (e : catInfinity.{u}.Edge x y)
    (hx : x = x') (hy : y = y') :
    S.hom (catInfinity.edgeFunctor (e.ofEq hx hy)) ↔ S.hom (catInfinity.edgeFunctor e) := by
  subst hx hy
  exact Iff.rfl

/-- Vertex membership in `catInfinitySubcategoryOfSpec S` is precisely `S.obj (catInfinity.vertexEquiv v)`. -/
theorem mem_catInfinitySubcategoryOfSpec_vertex_iff (S : CatInfinitySubcategorySpec.{u})
    (v : catInfinity.{u} _⦋0⦌) :
    v ∈ (catInfinitySubcategoryOfSpec S).obj (op ⦋0⦌) ↔ S.obj (catInfinity.vertexEquiv v) := by
  rw [mem_catInfinitySubcategoryOfSpec_iff]
  constructor
  · intro h; simpa using h.1 (𝟙 ⦋0⦌)
  · intro hv
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hi : i = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      subst hi; simpa using hv
    · have hθ : θ = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
      subst hθ
      have hSrc : catInfinity.{u}.δ 1 (catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v) = v :=
        (Edge.id v).src_eq
      have hTgt : catInfinity.{u}.δ 0 (catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v) = v :=
        (Edge.id v).tgt_eq
      have hEdge : Edge.mk' (catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v) =
          (Edge.id v).ofEq hSrc.symm hTgt.symm := Edge.ext rfl
      rw [hEdge, hom_of_edge_ofEq, catInfinity.edgeFunctor_id]
      exact S.hom_id _ hv

private theorem hom_edge_mk'_map_id (S : CatInfinitySubcategorySpec.{u})
    (e : catInfinity.{u} _⦋1⦌) :
    S.hom (catInfinity.edgeFunctor (Edge.mk' (catInfinity.{u}.map (𝟙 ⦋1⦌).op e))) ↔
      S.hom (catInfinity.edgeFunctor (Edge.mk' e)) := by
  have h : catInfinity.{u}.map (𝟙 ⦋1⦌).op e = e := by rw [op_id, sset_map_id_apply]
  rw [h]

private theorem map_id_edge_eq {X : SSet.{v}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    X.map (𝟙 ⦋1⦌).op e.edge = e.edge := by
  rw [op_id, sset_map_id_apply]

/-- Edge membership in `catInfinitySubcategoryOfSpec S` is precisely `S.obj src ∧ S.obj tgt ∧ S.hom (edgeFunctor e)`. -/
theorem mem_catInfinitySubcategoryOfSpec_edge_iff (S : CatInfinitySubcategorySpec.{u})
    {x y : catInfinity.{u} _⦋0⦌} (e : catInfinity.{u}.Edge x y) :
    e.edge ∈ (catInfinitySubcategoryOfSpec S).obj (op ⦋1⦌) ↔
      S.obj (catInfinity.vertexEquiv x) ∧ S.obj (catInfinity.vertexEquiv y) ∧
        S.hom (catInfinity.edgeFunctor e) := by
  rw [mem_catInfinitySubcategoryOfSpec_iff]
  constructor
  · intro h
    have hx : S.obj (catInfinity.vertexEquiv x) := by
      have h1 := h.1 (SimplexCategory.δ (1 : Fin 2))
      change S.obj (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 e.edge)) at h1
      rwa [e.src_eq] at h1
    have hy : S.obj (catInfinity.vertexEquiv y) := by
      have h0 := h.1 (SimplexCategory.δ (0 : Fin 2))
      change S.obj (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 e.edge)) at h0
      rwa [e.tgt_eq] at h0
    have he : S.hom (catInfinity.edgeFunctor e) := by
      have h1 := h.2 (𝟙 ⦋1⦌)
      have hSrc : catInfinity.{u}.δ 1 (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = x := by
        rw [map_id_edge_eq]; exact e.src_eq
      have hTgt : catInfinity.{u}.δ 0 (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = y := by
        rw [map_id_edge_eq]; exact e.tgt_eq
      have hE : Edge.mk' (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = e.ofEq hSrc.symm hTgt.symm :=
        Edge.ext (map_id_edge_eq e)
      rw [hE, hom_of_edge_ofEq] at h1
      exact h1
    exact ⟨hx, hy, he⟩
  · rintro ⟨hx, hy, he⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hk : i.toOrderHom 0 = 0 ∨ i.toOrderHom 0 = 1 := by
        generalize i.toOrderHom 0 = k; fin_cases k <;> simp
      rcases hk with h0 | h1
      · have hi : i = SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j; exact congrArg Fin.val h0
        rw [hi]; change S.obj (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 e.edge))
        rwa [e.src_eq]
      · have hi : i = SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j; exact congrArg Fin.val h1
        rw [hi]; change S.obj (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 e.edge))
        rwa [e.tgt_eq]
    · have hCases : (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 0) ∨
          (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 1) ∨
          (θ.toOrderHom 0 = 1 ∧ θ.toOrderHom 1 = 1) := by
        have hle := θ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
        generalize θ.toOrderHom 0 = p at hle ⊢
        generalize θ.toOrderHom 1 = q at hle ⊢
        fin_cases p <;> fin_cases q <;> simp_all
      rcases hCases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val h1
        have hMem : catInfinity.{u}.map θ.op e.edge ∈ (catInfinitySubcategoryOfSpec S).obj (op ⦋1⦌) := by
          rw [hθ, op_comp, sset_map_comp_apply]
          change catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op (catInfinity.{u}.δ 1 e.edge) ∈ _
          rw [e.src_eq]
          exact (catInfinitySubcategoryOfSpec S).map (SimplexCategory.σ (0 : Fin 1)).op
            ((mem_catInfinitySubcategoryOfSpec_vertex_iff S x).2 hx)
        have hEq := ((mem_catInfinitySubcategoryOfSpec_iff S _).1 hMem).2 (𝟙 ⦋1⦌)
        exact (hom_edge_mk'_map_id S _).1 hEq
      · have hθ : θ = 𝟙 ⦋1⦌ := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val h1
        subst hθ
        have hSrc : catInfinity.{u}.δ 1 (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = x := by
          rw [map_id_edge_eq]; exact e.src_eq
        have hTgt : catInfinity.{u}.δ 0 (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = y := by
          rw [map_id_edge_eq]; exact e.tgt_eq
        have hE : Edge.mk' (catInfinity.{u}.map (𝟙 ⦋1⦌).op e.edge) = e.ofEq hSrc.symm hTgt.symm :=
          Edge.ext (map_id_edge_eq e)
        rw [hE, hom_of_edge_ofEq]
        exact he
      · have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val h1
        have hMem : catInfinity.{u}.map θ.op e.edge ∈ (catInfinitySubcategoryOfSpec S).obj (op ⦋1⦌) := by
          rw [hθ, op_comp, sset_map_comp_apply]
          change catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op (catInfinity.{u}.δ 0 e.edge) ∈ _
          rw [e.tgt_eq]
          exact (catInfinitySubcategoryOfSpec S).map (SimplexCategory.σ (0 : Fin 1)).op
            ((mem_catInfinitySubcategoryOfSpec_vertex_iff S y).2 hy)
        have hEq := ((mem_catInfinitySubcategoryOfSpec_iff S _).1 hMem).2 (𝟙 ⦋1⦌)
        exact (hom_edge_mk'_map_id S _).1 hEq

/-- The homotopy category of `catInfinitySubcategoryOfSpec S` is equivalent to the ordinary subcategory
`CatInfinityHomotopySubcategory S` of `catInfinity.{u}.HomotopyCategory`. -/
def catInfinitySubcategoryOfSpec_homotopyCategory_equiv (S : CatInfinitySubcategorySpec.{u}) :
    (catInfinitySubcategoryOfSpec S : SSet.{u + 1}).HomotopyCategory ≌
      CatInfinityHomotopySubcategory S := by
  let sub := catInfinitySubcategoryOfSpec S
  letI : (sub : SSet.{u + 1}).Quasicategory := quasicategory_catInfinitySubcategoryOfSpec S
  let F₀ (x : (sub : SSet.{u + 1}) _⦋0⦌) : CatInfinityHomotopySubcategory S :=
    ⟨HomotopyCategory.mk x.1, (mem_catInfinitySubcategoryOfSpec_vertex_iff S x.1).1 x.2⟩
  let F₁ {x y : (sub : SSet.{u + 1}) _⦋0⦌} (e : ((truncation 2).obj (sub : SSet.{u + 1})).Edge x y) :
      F₀ x ⟶ F₀ y :=
    let e' : (sub : SSet.{u + 1}).Edge x y := Edge.ofTruncated e
    ⟨HomotopyCategory.homMk (e'.map sub.ι),
      (CatInfinityHomotopySubcategory.homProp_iff_forall S (e'.map sub.ι)).2
        ((mem_catInfinitySubcategoryOfSpec_edge_iff S (e'.map sub.ι)).1 e'.edge.2).2.2⟩
  have hF_id (x : (sub : SSet.{u + 1}) _⦋0⦌) : F₁ (Truncated.Edge.id x) = 𝟙 (F₀ x) := by
    apply Subtype.ext
    have hId : (Edge.ofTruncated (Truncated.Edge.id x)).map sub.ι = Edge.id x.1 := Edge.ext rfl
    change HomotopyCategory.homMk ((Edge.ofTruncated (Truncated.Edge.id x)).map sub.ι) =
      𝟙 (HomotopyCategory.mk x.1)
    rw [hId]
    exact HomotopyCategory.homMk_id x.1
  have hF_comp {x y z : (sub : SSet.{u + 1}) _⦋0⦌}
      {e₁ : ((truncation 2).obj (sub : SSet.{u + 1})).Edge x y}
      {e₂ : ((truncation 2).obj (sub : SSet.{u + 1})).Edge y z}
      {e₃ : ((truncation 2).obj (sub : SSet.{u + 1})).Edge x z}
      (t : e₁.CompStruct e₂ e₃) : F₁ e₁ ≫ F₁ e₂ = F₁ e₃ := by
    apply Subtype.ext
    have tC : Edge.CompStruct ((Edge.ofTruncated e₁).map sub.ι)
        ((Edge.ofTruncated e₂).map sub.ι) ((Edge.ofTruncated e₃).map sub.ι) :=
      Edge.CompStruct.mk t.simplex.1 (congrArg Subtype.val t.d₂)
        (congrArg Subtype.val t.d₀) (congrArg Subtype.val t.d₁)
    exact HomotopyCategory.homMk_comp_homMk tC
  let G : (sub : SSet.{u + 1}).HomotopyCategory ⥤ CatInfinityHomotopySubcategory S :=
    Truncated.HomotopyCategory.lift F₀ F₁ hF_id hF_comp
  have hG_map {x y : (sub : SSet.{u + 1}) _⦋0⦌} (e : (sub : SSet.{u + 1}).Edge x y) :
      (G.map (HomotopyCategory.homMk e)).1 = HomotopyCategory.homMk (e.map sub.ι) :=
    congrArg Subtype.val (Truncated.HomotopyCategory.lift_map_homMk F₀ F₁ hF_id hF_comp e.toTruncated)
  haveI : G.EssSurj := ⟨fun a ↦ by
    let xC : catInfinity.{u} _⦋0⦌ := HomotopyCategory.objEquiv a.obj
    have hxMem : xC ∈ sub.obj (op ⦋0⦌) := (mem_catInfinitySubcategoryOfSpec_vertex_iff S xC).2 a.prop
    refine ⟨HomotopyCategory.mk ⟨xC, hxMem⟩, ⟨eqToIso ?_⟩⟩
    cases a with | mk obj prop =>
    have hObj : HomotopyCategory.mk (HomotopyCategory.objEquiv obj) = obj :=
      HomotopyCategory.objEquiv.symm_apply_apply obj
    dsimp [G, F₀, xC]
    exact (by cases hObj; rfl :
      (⟨HomotopyCategory.mk (HomotopyCategory.objEquiv obj), _⟩ :
        CatInfinityHomotopySubcategory S) = ⟨obj, prop⟩)⟩
  haveI : G.Faithful := ⟨fun {a b} m₁ m₂ hm ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = a :=
      ⟨HomotopyCategory.objEquiv a, HomotopyCategory.objEquiv.symm_apply_apply a⟩
    obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = b :=
      ⟨HomotopyCategory.objEquiv b, HomotopyCategory.objEquiv.symm_apply_apply b⟩
    obtain ⟨e₁, rfl⟩ := homMk_surjective_of_quasicategory m₁
    obtain ⟨e₂, rfl⟩ := homMk_surjective_of_quasicategory m₂
    have hEqC : HomotopyCategory.homMk (e₁.map sub.ι) = HomotopyCategory.homMk (e₂.map sub.ι) :=
      (hG_map e₁).symm.trans ((congrArg Subtype.val hm).trans (hG_map e₂))
    obtain ⟨t⟩ := exists_leftHomotopy_of_homMk_eq hEqC
    have htMem : t.simplex ∈ sub.obj (op ⦋2⦌) := by
      rw [mem_catInfinitySubcategoryOfSpec_iff]
      refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
      · have hk : ∃ k : Fin 3, i.toOrderHom 0 = k := ⟨i.toOrderHom 0, rfl⟩
        obtain ⟨k, hk⟩ := hk
        fin_cases k
        · have hi : i = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j; exact congrArg Fin.val hk
          rw [hi, op_comp, sset_map_comp_apply]
          have hv : catInfinity.{u}.map (SimplexCategory.δ (1 : Fin 2)).op
              (catInfinity.{u}.map (SimplexCategory.δ (2 : Fin 3)).op t.simplex) = x.1 := by
            change catInfinity.{u}.δ 1 (catInfinity.{u}.δ 2 t.simplex) = x.1
            rw [t.d₂]; exact (e₁.map sub.ι).src_eq
          rw [hv]; exact (mem_catInfinitySubcategoryOfSpec_vertex_iff S x.1).1 x.2
        · have hi : i = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j; exact congrArg Fin.val hk
          rw [hi, op_comp, sset_map_comp_apply]
          have hv : catInfinity.{u}.map (SimplexCategory.δ (0 : Fin 2)).op
              (catInfinity.{u}.map (SimplexCategory.δ (2 : Fin 3)).op t.simplex) = y.1 := by
            change catInfinity.{u}.δ 0 (catInfinity.{u}.δ 2 t.simplex) = y.1
            rw [t.d₂]; exact (e₁.map sub.ι).tgt_eq
          rw [hv]; exact (mem_catInfinitySubcategoryOfSpec_vertex_iff S y.1).1 y.2
        · have hi : i = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j; exact congrArg Fin.val hk
          rw [hi, op_comp, sset_map_comp_apply]
          have hv : catInfinity.{u}.map (SimplexCategory.δ (0 : Fin 2)).op
              (catInfinity.{u}.map (SimplexCategory.δ (1 : Fin 3)).op t.simplex) = y.1 := by
            change catInfinity.{u}.δ 0 (catInfinity.{u}.δ 1 t.simplex) = y.1
            rw [t.d₁]; exact (e₂.map sub.ι).tgt_eq
          rw [hv]; exact (mem_catInfinitySubcategoryOfSpec_vertex_iff S y.1).1 y.2
      · have hMemEdge (hMem : catInfinity.{u}.map θ.op t.simplex ∈ sub.obj (op ⦋1⦌)) :
            S.hom (catInfinity.edgeFunctor (Edge.mk' (catInfinity.{u}.map θ.op t.simplex))) :=
          (hom_edge_mk'_map_id S _).1 (((mem_catInfinitySubcategoryOfSpec_iff S _).1 hMem).2 (𝟙 ⦋1⦌))
        apply hMemEdge
        have hCases : (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 0) ∨
            (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 1) ∨
            (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 2) ∨
            (θ.toOrderHom 0 = 1 ∧ θ.toOrderHom 1 = 1) ∨
            (θ.toOrderHom 0 = 1 ∧ θ.toOrderHom 1 = 2) ∨
            (θ.toOrderHom 0 = 2 ∧ θ.toOrderHom 1 = 2) := by
          have hle := θ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
          generalize θ.toOrderHom 0 = p at hle ⊢
          generalize θ.toOrderHom 1 = q at hle ⊢
          fin_cases p <;> fin_cases q <;> simp_all
        rcases hCases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
              SimplexCategory.δ (2 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ, op_comp, op_comp, sset_map_comp_apply, sset_map_comp_apply]
          have hv : catInfinity.{u}.δ 1 (catInfinity.{u}.δ 2 t.simplex) = x.1 := by
            rw [t.d₂]; exact (e₁.map sub.ι).src_eq
          change catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
            (catInfinity.{u}.δ 1 (catInfinity.{u}.δ 2 t.simplex)) ∈ _
          rw [hv]; exact sub.map (SimplexCategory.σ (0 : Fin 1)).op x.2
        · have hθ : θ = SimplexCategory.δ (2 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ]; change catInfinity.{u}.δ 2 t.simplex ∈ _; rw [t.d₂]; exact e₁.edge.2
        · have hθ : θ = SimplexCategory.δ (1 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ]; change catInfinity.{u}.δ 1 t.simplex ∈ _; rw [t.d₁]; exact e₂.edge.2
        · have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
              SimplexCategory.δ (2 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ, op_comp, op_comp, sset_map_comp_apply, sset_map_comp_apply]
          have hv : catInfinity.{u}.δ 0 (catInfinity.{u}.δ 2 t.simplex) = y.1 := by
            rw [t.d₂]; exact (e₁.map sub.ι).tgt_eq
          change catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
            (catInfinity.{u}.δ 0 (catInfinity.{u}.δ 2 t.simplex)) ∈ _
          rw [hv]; exact sub.map (SimplexCategory.σ (0 : Fin 1)).op y.2
        · have hθ : θ = SimplexCategory.δ (0 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ]; change catInfinity.{u}.δ 0 t.simplex ∈ _; rw [t.d₀]
          exact sub.map (SimplexCategory.σ (0 : Fin 1)).op y.2
        · have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
              SimplexCategory.δ (1 : Fin 3) := by
            apply SimplexCategory.Hom.ext; ext j; fin_cases j
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
          rw [hθ, op_comp, op_comp, sset_map_comp_apply, sset_map_comp_apply]
          have hv : catInfinity.{u}.δ 0 (catInfinity.{u}.δ 1 t.simplex) = y.1 := by
            rw [t.d₁]; exact (e₂.map sub.ι).tgt_eq
          change catInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
            (catInfinity.{u}.δ 0 (catInfinity.{u}.δ 1 t.simplex)) ∈ _
          rw [hv]; exact sub.map (SimplexCategory.σ (0 : Fin 1)).op y.2
    let tSub : Edge.CompStruct e₁ (.id y) e₂ :=
      Edge.CompStruct.mk ⟨t.simplex, htMem⟩ (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)
    rw [← HomotopyCategory.homMk_comp_homMk tSub, HomotopyCategory.homMk_id, Category.comp_id]⟩
  haveI : G.Full := ⟨fun {a b} g ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = a :=
      ⟨HomotopyCategory.objEquiv a, HomotopyCategory.objEquiv.symm_apply_apply a⟩
    obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = b :=
      ⟨HomotopyCategory.objEquiv b, HomotopyCategory.objEquiv.symm_apply_apply b⟩
    obtain ⟨eC, heC, hQ⟩ := g.2
    have heMem : eC.edge ∈ sub.obj (op ⦋1⦌) :=
      (mem_catInfinitySubcategoryOfSpec_edge_iff S eC).2
        ⟨(mem_catInfinitySubcategoryOfSpec_vertex_iff S x.1).1 x.2,
          (mem_catInfinitySubcategoryOfSpec_vertex_iff S y.1).1 y.2, hQ⟩
    let eSub : (sub : SSet.{u + 1}).Edge x y :=
      Edge.mk ⟨eC.edge, heMem⟩ (Subtype.ext eC.src_eq) (Subtype.ext eC.tgt_eq)
    refine ⟨HomotopyCategory.homMk eSub, Subtype.ext ?_⟩
    rw [hG_map eSub]
    have hMapEq : eSub.map sub.ι = eC := Edge.ext rfl
    rw [hMapEq]
    exact heC⟩
  haveI : G.IsEquivalence := {}
  exact G.asEquivalence

end CatInfinitySubcategory

/-! ### Section 3: Invariance and composition of `IsSmallKappaContinuous`, `IsAccKappaFunctor`, and `IsAccessibleFunctor` -/

section FunctorPredicates

/-- The identity functor on a quasicategory with small `κ`-filtered colimits is `κ`-continuous. -/
theorem IsSmallKappaContinuous.id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ :=
  AccessibleFunctorsDefinition.isSmallKappaContinuous_id hC

/-- `IsSmallKappaContinuous` is invariant under homotopy of functors. -/
theorem IsSmallKappaContinuous.of_areHomotopic {C D : SSet.{u}} {κ : Cardinal.{v}}
    {F G : C ⟶ D} (h : AreHomotopic F G) (hF : IsSmallKappaContinuous.{u, v, w} F κ) :
    IsSmallKappaContinuous.{u, v, w} G κ :=
  AccessibleFunctorsDefinition.isSmallKappaContinuous_of_areHomotopic h hF

/-- Any categorical equivalence out of a quasicategory admitting small `κ`-filtered colimits is
`κ`-continuous. -/
theorem IsSmallKappaContinuous.of_categoricalEquivalences {C D : SSet.{u}} [D.Quasicategory]
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    {e : C ⟶ D} (he : SSet.categoricalEquivalences e) :
    IsSmallKappaContinuous.{u, v, w} e κ :=
  AccessibleFunctorsDefinition.isSmallKappaContinuous_of_categoricalEquivalences he hC

/-- Homotopic functors send every vertex to isomorphic objects in the homotopy category. -/
theorem nonempty_iso_app_of_areHomotopic {C D : SSet.{u}} [D.Quasicategory]
    {F G : C ⟶ D} (h : AreHomotopic F G) (x : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq F G).1 h)
  let c : SSet.coherentIso.{u} ⟶ D :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 SSet.coherentIso.{u}) ≫ H
  have hAt (v : SSet.coherentIso.{u} _⦋0⦌) :
      c.app (op ⦋0⦌) v =
        (CartesianMonoidalCategory.lift (𝟙 C) (SSet.const v) ≫ H).app (op ⦋0⦌) x := by
    have hPt : SSet.const (X := (Δ[0] : SSet.{u})) v ≫ c =
        SSet.const (X := (Δ[0] : SSet.{u})) x ≫
          CartesianMonoidalCategory.lift (𝟙 C) (SSet.const v) ≫ H := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.comp_id]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const]
    have hEq := congrArg SSet.yonedaEquiv hPt
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at hEq
    exact hEq
  have hc0 : c.app (op ⦋0⦌) SSet.coherentIso.x₀ = F.app (op ⦋0⦌) x := by
    rw [hAt, h₀]
  have hc1 : c.app (op ⦋0⦌) SSet.coherentIso.x₁ = G.app (op ⦋0⦌) x := by
    rw [hAt, h₁]
  have hIsoEdge : IsIso (HomotopyCategory.homMk (SSet.coherentIso.hom.map c)) :=
    (isIso_homMk_iff_nonempty_invStruct (SSet.coherentIso.hom.map c)).2
      ⟨SSet.coherentIso.invStructHom.map c⟩
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hc0.symm) ≪≫
    asIso (HomotopyCategory.homMk (SSet.coherentIso.hom.map c)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hc1)⟩

/-- **HTT Definition 5.4.2.14(2)**: a functor `F : C ⟶ D` is a morphism of `Acc_κ` if it is
`κ`-continuous and preserves `κ`-compact objects. -/
def IsAccKappaFunctor (κ : Cardinal.{u}) {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
    ∀ x : C _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ x →
      IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)

theorem IsAccKappaFunctor.id {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    IsAccKappaFunctor.{u} κ (𝟙 C) :=
  ⟨IsSmallKappaContinuous.id hC, fun _ hx ↦ hx⟩

theorem IsAccKappaFunctor.comp {C D E : SSet.{u + 1}} {κ : Cardinal.{u}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccKappaFunctor.{u} κ F) (hG : IsAccKappaFunctor.{u} κ G) :
    IsAccKappaFunctor.{u} κ (F ≫ G) :=
  ⟨hF.1.comp hG.1, fun x hx ↦ hG.2 _ (hF.2 x hx)⟩

theorem IsAccKappaFunctor.of_areHomotopic {C D : SSet.{u + 1}} {κ : Cardinal.{u}}
    {F G : C ⟶ D} (h : AreHomotopic F G) (hF : IsAccKappaFunctor.{u} κ F) :
    IsAccKappaFunctor.{u} κ G := by
  let : D.Quasicategory := hF.1.codomain
  refine ⟨hF.1.of_areHomotopic h, fun x hx ↦ ?_⟩
  obtain ⟨iso⟩ := nonempty_iso_app_of_areHomotopic h x
  exact (hF.2 x hx).of_iso iso

theorem IsAccKappaFunctor.of_categoricalEquivalences {C D : SSet.{u + 1}} [D.Quasicategory]
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    {e : C ⟶ D} (he : SSet.categoricalEquivalences e) :
    IsAccKappaFunctor.{u} κ e := by
  let : C.Quasicategory := hC.quasicategory
  exact ⟨IsSmallKappaContinuous.of_categoricalEquivalences hC he,
    fun _ hx ↦ isKappaCompactObject_of_categoricalEquivalences he hx⟩

theorem IsAccessibleFunctor.id {C : SSet.{u + 1}} (hC : IsAccessibleQuasicategory.{u, u + 1} C) :
    IsAccessibleFunctor.{u, u + 1} (𝟙 C) :=
  let ⟨_, hκ⟩ := hC.2
  IsAccessibleFunctor.id_of_hasSmallKappaFilteredColimits hκ.1

theorem IsAccessibleFunctor.of_areHomotopic {C D : SSet.{u + 1}} {F G : C ⟶ D}
    (h : AreHomotopic F G) (hF : IsAccessibleFunctor.{u, u + 1} F) :
    IsAccessibleFunctor.{u, u + 1} G :=
  let ⟨κ, hκ⟩ := hF
  ⟨κ, hκ.of_areHomotopic h⟩

theorem IsAccessibleFunctor.of_categoricalEquivalences_of_isAccessible {C D : SSet.{u + 1}}
    [D.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C) {e : C ⟶ D}
    (he : SSet.categoricalEquivalences e) :
    IsAccessibleFunctor.{u, u + 1} e :=
  let ⟨κ, hκ⟩ := hC.2
  ⟨κ, IsSmallKappaContinuous.of_categoricalEquivalences hκ.1 he⟩

/-- Every `κ`-accessible quasicategory in `SSet.{u + 1}` is locally `u`-small. -/
theorem IsKappaAccessibleQuasicategory.isLocallySmall {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsLocallySmallQuasicategory.{u, u + 1} C :=
  locallySmall_of_isKappaAccessible hC

/-- Every `κ`-accessible quasicategory in `SSet.{u + 1}` is accessible. -/
theorem IsKappaAccessibleQuasicategory.isAccessible {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsAccessibleQuasicategory.{u, u + 1} C :=
  ⟨hC.isLocallySmall, κ, hC⟩

/-- A quasicategory in `SSet.{u + 1}` is accessible if and only if it is `κ`-accessible for some
`u`-small regular cardinal `κ` (local `u`-smallness follows automatically). -/
theorem isAccessibleQuasicategory_iff_exists_isKappaAccessible (C : SSet.{u + 1}) :
    IsAccessibleQuasicategory.{u, u + 1} C ↔
      ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
  ⟨fun h ↦ h.2, fun ⟨_, hκ⟩ ↦ hκ.isAccessible⟩

end FunctorPredicates

/-! ### Section 4: HTT Remark 5.4.2.13 (uniform rank for accessible functors and finite diagrams) -/

section UniformRank

/-- Transport `IsSmallKappaContinuous` across vertex equalities. -/
private theorem isSmallKappaContinuous_transport {v₁ v₂ w₁ w₂ : largeCatInfinity.{u} _⦋0⦌}
    (h₁ : v₁ = w₁) (h₂ : v₂ = w₂)
    (F : (catInfinity.vertexEquiv v₁).1 ⟶ (catInfinity.vertexEquiv v₂).1) {κ : Cardinal.{u}}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    IsSmallKappaContinuous.{u + 1, u, u}
      (eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₁.symm) ≫ F ≫
        eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₂)) κ := by
  subst h₁ h₂
  simpa using hF

/-- Untransport `IsSmallKappaContinuous` across vertex equalities. -/
private theorem isSmallKappaContinuous_untransport {v₁ v₂ w₁ w₂ : largeCatInfinity.{u} _⦋0⦌}
    (h₁ : v₁ = w₁) (h₂ : v₂ = w₂)
    (F : (catInfinity.vertexEquiv v₁).1 ⟶ (catInfinity.vertexEquiv v₂).1) {κ : Cardinal.{u}}
    (hF : IsSmallKappaContinuous.{u + 1, u, u}
      (eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₁.symm) ≫ F ≫
        eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₂)) κ) :
    IsSmallKappaContinuous.{u + 1, u, u} F κ := by
  subst h₁ h₂
  simpa using hF

/-- Transport compactness preservation across vertex equalities. -/
private theorem preserves_compact_untransport {v₁ v₂ w₁ w₂ : largeCatInfinity.{u} _⦋0⦌}
    (h₁ : v₁ = w₁) (h₂ : v₂ = w₂)
    (F : (catInfinity.vertexEquiv v₁).1 ⟶ (catInfinity.vertexEquiv v₂).1) {κ : Cardinal.{u}}
    (hPres : ∀ x : (catInfinity.vertexEquiv w₁).1 _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} κ x →
      IsKappaCompactObject.{u + 1, u, u} κ
        ((eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₁.symm) ≫ F ≫
          eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) h₂)).app (op ⦋0⦌) x)) :
    ∀ x : (catInfinity.vertexEquiv v₁).1 _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} κ x →
      IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
  subst h₁ h₂
  simpa using hPres

/-- **HTT Remark 5.4.2.13 (simplex form)**: for any `n`-simplex `σ` of `largeCatInfinity.{u}`
whose vertices are accessible quasicategories and whose edges are accessible functors, there
exists a single `u`-small regular cardinal `κ` such that every vertex of `σ` is `κ`-accessible
and every edge of `σ` is `κ`-continuous and preserves `κ`-compact objects. -/
theorem exists_accKappa_of_simplex {n : SimplexCategoryᵒᵖ} (σ : (largeCatInfinity.{u}).obj n)
    (hV : ∀ i : ⦋0⦌ ⟶ n.unop,
      IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1)
    (hE : ∀ θ : ⦋1⦌ ⟶ n.unop,
      IsAccessibleFunctor.{u, u + 1} (catInfinity.edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map θ.op σ)))) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      (∀ i : ⦋0⦌ ⟶ n.unop,
        IsKappaAccessibleQuasicategory.{u + 1, u, u}
          (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1 κ) ∧
      (∀ θ : ⦋1⦌ ⟶ n.unop,
        IsAccKappaFunctor.{u} κ
          (catInfinity.edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map θ.op σ)))) := by
  classical
  -- Vertex accessibility witnesses (retained even in dimension 0).
  let κV (i : ⦋0⦌ ⟶ n.unop) : Cardinal.{u} := (hV i).2.choose
  have hκV (i : ⦋0⦌ ⟶ n.unop) :
      IsKappaAccessibleQuasicategory.{u + 1, u, u}
        (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1 (κV i) :=
    (hV i).2.choose_spec
  -- Uniform sharp threshold for each edge via `AccessibleFunctorSmallData`.
  let src (θ : ⦋1⦌ ⟶ n.unop) : ⦋0⦌ ⟶ n.unop := SimplexCategory.δ (1 : Fin 2) ≫ θ
  let tgt (θ : ⦋1⦌ ⟶ n.unop) : ⦋0⦌ ⟶ n.unop := SimplexCategory.δ (0 : Fin 2) ≫ θ
  have hSrcEq (θ : ⦋1⦌ ⟶ n.unop) :
      largeCatInfinity.{u}.δ 1 (largeCatInfinity.{u}.map θ.op σ) =
        largeCatInfinity.{u}.map (src θ).op σ := by
    dsimp only [src]; rw [op_comp, sset_map_comp_apply]; rfl
  have hTgtEq (θ : ⦋1⦌ ⟶ n.unop) :
      largeCatInfinity.{u}.δ 0 (largeCatInfinity.{u}.map θ.op σ) =
        largeCatInfinity.{u}.map (tgt θ).op σ := by
    dsimp only [tgt]; rw [op_comp, sset_map_comp_apply]; rfl
  let edgeFun (θ : ⦋1⦌ ⟶ n.unop) :
      (catInfinity.vertexEquiv (largeCatInfinity.{u}.map (src θ).op σ)).1 ⟶
        (catInfinity.vertexEquiv (largeCatInfinity.{u}.map (tgt θ).op σ)).1 :=
    eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (hSrcEq θ).symm) ≫
      catInfinity.edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map θ.op σ)) ≫
      eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) (hTgtEq θ))
  have hEdgeAcc (θ : ⦋1⦌ ⟶ n.unop) :
      AccessibleFunctorSmallData.IsAccessibleFunctor (edgeFun θ) := by
    obtain ⟨σθ, hσθ⟩ := hE θ
    exact ⟨σθ, isSmallKappaContinuous_transport (hSrcEq θ) (hTgtEq θ) _ hσθ⟩
  have hThreshEx (θ : ⦋1⦌ ⟶ n.unop) :=
    AccessibleFunctorSmallData.exists_sharpThreshold_smallData_of_accessibleFunctor
      (hV (src θ)) (hV (tgt θ)) (hEdgeAcc θ)
  let threshold (θ : ⦋1⦌ ⟶ n.unop) : Cardinal.{u} := (hThreshEx θ).choose
  have hThreshold (θ : ⦋1⦌ ⟶ n.unop) := (hThreshEx θ).choose_spec
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max (⨆ i, κV i) (⨆ θ, threshold θ))
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  let κ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hκ_reg : κ.IsRegular :=
    Cardinal.isRegular_succ (hμ_inf.trans (Cardinal.cantor μ).le)
  refine ⟨κ, hκ_reg, fun i ↦ ?_, fun θ ↦ ?_⟩
  · have hle : κV i ≤ μ :=
      (le_ciSup Cardinal.bddAbove_of_small i).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact (hκV i).of_hasSharpCardinalBound hκ_reg (hasSharpCardinalBound_succ_two_pow hle hμ_inf)
  · have hle : threshold θ ≤ μ :=
      (le_ciSup Cardinal.bddAbove_of_small θ).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨_, _, hCont, hPres⟩ :=
      (hThreshold θ).2 κ hκ_reg (hasSharpCardinalBound_succ_two_pow hle hμ_inf)
    exact ⟨isSmallKappaContinuous_untransport (hSrcEq θ) (hTgtEq θ) _ hCont,
      preserves_compact_untransport (hSrcEq θ) (hTgtEq θ) _ hPres⟩

/-- **HTT Remark 5.4.2.13**: for any accessible functor `F : C ⟶ D` between accessible
∞-categories `C, D : SSet.{u + 1}`, there exists a `u`-small regular cardinal `κ` such that
`C` and `D` are `κ`-accessible, `F` is `κ`-continuous, and `F` preserves `κ`-compact objects. -/
theorem exists_accKappa_of_isAccessibleFunctor {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    {F : C ⟶ D} (hF : IsAccessibleFunctor.{u, u + 1} F) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ ∧
      IsAccKappaFunctor.{u} κ F := by
  obtain ⟨κ, hκ, hCκ, hDκ, hFκ, hPres⟩ :=
    AccessibleFunctorSmallData.exists_smallDataCardinal_of_accessibleFunctor hC hD hF
  exact ⟨κ, hκ, hCκ, hDκ, hFκ, hPres⟩

end UniformRank

/-! ### Section 5: HTT Definition 5.4.2.14 (`accKappa` and `acc`) -/

section AccKappaAndAcc

/-- Subcategory specification for `Acc_κ ⊆ \widehat{Cat}_∞` (HTT Definition 5.4.2.14). -/
def accKappaSpec (κ : Cardinal.{u}) : CatInfinitySubcategorySpec.{u + 1} where
  obj C := IsKappaAccessibleQuasicategory.{u + 1, u, u} C.1 κ
  hom F := IsAccKappaFunctor.{u} κ F
  hom_of_areHomotopic h hF := hF.of_areHomotopic h
  hom_id _ hC := IsAccKappaFunctor.id hC.1
  hom_comp _ _ _ hF hG := hF.comp hG

/-- **HTT Definition 5.4.2.14**: the subcategory `Acc_κ ⊆ \widehat{Cat}_∞` (`largeCatInfinity.{u}`)
whose objects are the `κ`-accessible ∞-categories and whose morphisms are the `κ`-continuous
functors preserving `κ`-compact objects. -/
def accKappa (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  catInfinitySubcategoryOfSpec (accKappaSpec.{u} κ)

/-- The inclusion `accKappa.{u} κ ↪ largeCatInfinity.{u}` is an inner fibration. -/
theorem innerFibration_accKappa_ι (κ : Cardinal.{u}) :
    InnerFibration (accKappa.{u} κ).ι :=
  innerFibration_catInfinitySubcategoryOfSpec_ι (accKappaSpec.{u} κ)

/-- `Acc_κ` is a quasicategory. -/
instance quasicategory_accKappa (κ : Cardinal.{u}) :
    (accKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
  quasicategory_catInfinitySubcategoryOfSpec (accKappaSpec.{u} κ)

/-- An `n`-simplex of `largeCatInfinity.{u}` lies in `accKappa.{u} κ` if and only if every vertex
is a `κ`-accessible ∞-category and every edge is `κ`-continuous and preserves `κ`-compact
objects. -/
theorem mem_accKappa_iff (κ : Cardinal.{u}) {n : SimplexCategoryᵒᵖ}
    (σ : (largeCatInfinity.{u}).obj n) :
    σ ∈ (accKappa.{u} κ).obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop,
        IsKappaAccessibleQuasicategory.{u + 1, u, u}
          (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1 κ) ∧
      (∀ θ : ⦋1⦌ ⟶ n.unop,
        IsAccKappaFunctor.{u} κ
          (catInfinity.edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map θ.op σ)))) :=
  mem_catInfinitySubcategoryOfSpec_iff (accKappaSpec.{u} κ) σ

/-- HTT Definition 5.4.2.14(1): the objects (vertices) of `Acc_κ` are the `κ`-accessible
∞-categories. -/
theorem mem_accKappa_vertex_iff (κ : Cardinal.{u}) (v : largeCatInfinity.{u} _⦋0⦌) :
    v ∈ (accKappa.{u} κ).obj (op ⦋0⦌) ↔
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (catInfinity.vertexEquiv v).1 κ :=
  mem_catInfinitySubcategoryOfSpec_vertex_iff (accKappaSpec.{u} κ) v

/-- Every vertex of `Acc_κ` is locally `u`-small. -/
theorem mem_accKappa_vertex_isLocallySmall {κ : Cardinal.{u}} {v : largeCatInfinity.{u} _⦋0⦌}
    (hv : v ∈ (accKappa.{u} κ).obj (op ⦋0⦌)) :
    IsLocallySmallQuasicategory.{u, u + 1} (catInfinity.vertexEquiv v).1 :=
  ((mem_accKappa_vertex_iff κ v).1 hv).isLocallySmall

/-- Every vertex of `Acc_κ` is an accessible ∞-category. -/
theorem mem_accKappa_vertex_isAccessible {κ : Cardinal.{u}} {v : largeCatInfinity.{u} _⦋0⦌}
    (hv : v ∈ (accKappa.{u} κ).obj (op ⦋0⦌)) :
    IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv v).1 :=
  ((mem_accKappa_vertex_iff κ v).1 hv).isAccessible

/-- HTT Definition 5.4.2.14(2): an edge `e : C ⟶ D` of `largeCatInfinity.{u}` belongs to `Acc_κ`
if and only if `C` and `D` are `κ`-accessible and the corresponding functor is `κ`-continuous
and preserves `κ`-compact objects. -/
theorem mem_accKappa_edge_iff (κ : Cardinal.{u}) {x y : largeCatInfinity.{u} _⦋0⦌}
    (e : largeCatInfinity.{u}.Edge x y) :
    e.edge ∈ (accKappa.{u} κ).obj (op ⦋1⦌) ↔
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (catInfinity.vertexEquiv x).1 κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (catInfinity.vertexEquiv y).1 κ ∧
      IsAccKappaFunctor.{u} κ (catInfinity.edgeFunctor e) :=
  mem_catInfinitySubcategoryOfSpec_edge_iff (accKappaSpec.{u} κ) e

/-- `Acc_κ` is replete on objects: if `x ∈ Acc_κ` and `x ≅ y` in `largeCatInfinity.HomotopyCategory`,
then `y ∈ Acc_κ`. -/
theorem mem_accKappa_vertex_of_iso {κ : Cardinal.{u}} {x y : largeCatInfinity.{u} _⦋0⦌}
    (hx : x ∈ (accKappa.{u} κ).obj (op ⦋0⦌))
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    y ∈ (accKappa.{u} κ).obj (op ⦋0⦌) := by
  obtain ⟨e, he⟩ := homMk_surjective_of_quasicategory iso.hom
  have hIso : IsIso (HomotopyCategory.homMk e) := by rw [he]; infer_instance
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences e).1 hIso
  let := (catInfinity.vertexEquiv x).2
  let := (catInfinity.vertexEquiv y).2
  exact (mem_accKappa_vertex_iff κ y).2
    (isKappaAccessibleQuasicategory_of_categoricalEquivalences hCat
      ((mem_accKappa_vertex_iff κ x).1 hx))

/-- `Acc_κ` is replete on morphisms: every equivalence edge in `largeCatInfinity.{u}` whose
source belongs to `Acc_κ` lies in `Acc_κ`. -/
theorem mem_accKappa_edge_of_isIso {κ : Cardinal.{u}} {x y : largeCatInfinity.{u} _⦋0⦌}
    (hx : x ∈ (accKappa.{u} κ).obj (op ⦋0⦌))
    (e : largeCatInfinity.{u}.Edge x y) (he : IsIso (HomotopyCategory.homMk e)) :
    e.edge ∈ (accKappa.{u} κ).obj (op ⦋1⦌) := by
  have hy := mem_accKappa_vertex_of_iso hx (asIso (HomotopyCategory.homMk e))
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences e).1 he
  let := (catInfinity.vertexEquiv y).2
  exact (mem_accKappa_edge_iff κ e).2
    ⟨(mem_accKappa_vertex_iff κ x).1 hx,
      (mem_accKappa_vertex_iff κ y).1 hy,
      IsAccKappaFunctor.of_categoricalEquivalences ((mem_accKappa_vertex_iff κ x).1 hx).1 hCat⟩

/-- For non-regular `κ`, `accKappa.{u} κ` is empty. -/
theorem accKappa_eq_bot_of_not_isRegular {κ : Cardinal.{u}} (hκ : ¬ κ.IsRegular) :
    accKappa.{u} κ = ⊥ := by
  ext n σ
  simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
  intro hσ
  let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  exact hκ (((mem_accKappa_iff κ σ).1 hσ).1 i).1.isRegular

/-- The ordinary homotopy category of `accKappa.{u} κ` is equivalent to the subcategory of
`largeCatInfinity.{u}.HomotopyCategory` spanned by `κ`-accessible ∞-categories and
`κ`-continuous, `κ`-compact-preserving functors. -/
def accKappa_homotopyCategory_equiv (κ : Cardinal.{u}) :
    (accKappa.{u} κ : SSet.{u + 2}).HomotopyCategory ≌
      CatInfinityHomotopySubcategory (accKappaSpec.{u} κ) :=
  catInfinitySubcategoryOfSpec_homotopyCategory_equiv (accKappaSpec.{u} κ)

/-- **HTT Definition 5.4.2.14**: the ∞-category `Acc = ⋃_κ Acc_κ ⊆ \widehat{Cat}_∞` of accessible
∞-categories, defined literally as the union over all `u`-small regular cardinals `κ`. -/
def acc : (largeCatInfinity.{u}).Subcomplex :=
  ⨆ (κ : Cardinal.{u}) (_ : κ.IsRegular), accKappa.{u} κ

/-- Every `Acc_κ` is a subcomplex of `Acc` (for regular `κ`, directly from the union; for
non-regular `κ`, `Acc_κ = ⊥`). -/
theorem accKappa_le_acc (κ : Cardinal.{u}) : accKappa.{u} κ ≤ acc.{u} := by
  by_cases hκ : κ.IsRegular
  · exact le_iSup₂ (f := fun (τ : Cardinal.{u}) (_ : τ.IsRegular) ↦ accKappa.{u} τ) κ hκ
  · rw [accKappa_eq_bot_of_not_isRegular hκ]
    exact bot_le

/-- `acc.{u}` equals the unrestricted union `⨆ κ, accKappa.{u} κ`. -/
theorem acc_eq_iSup : acc.{u} = ⨆ κ : Cardinal.{u}, accKappa.{u} κ := by
  apply le_antisymm
  · exact iSup₂_le fun κ _ ↦ le_iSup (fun τ ↦ accKappa.{u} τ) κ
  · exact iSup_le fun κ ↦ accKappa_le_acc κ

/-- Subcategory specification for `Acc ⊆ \widehat{Cat}_∞` (accessible ∞-categories and accessible
functors). -/
def accSpec : CatInfinitySubcategorySpec.{u + 1} where
  obj C := IsAccessibleQuasicategory.{u, u + 1} C.1
  hom F := IsAccessibleFunctor.{u, u + 1} F
  hom_of_areHomotopic h hF := hF.of_areHomotopic h
  hom_id _ hC := IsAccessibleFunctor.id hC
  hom_comp _ _ _ hF hG := hF.comp hG

/-- The direct HTT §1.2.11 subcategory of `largeCatInfinity.{u}` spanned by accessible
∞-categories and accessible functors. -/
def accDirectSubcategory : (largeCatInfinity.{u}).Subcomplex :=
  catInfinitySubcategoryOfSpec accSpec.{u}

/-- **Key structural theorem (HTT Remark 5.4.2.13 + Definition 5.4.2.14)**: the literal union
`Acc = ⋃_κ Acc_κ` equals the HTT §1.2.11 subcategory of `largeCatInfinity.{u}` spanned by all
accessible ∞-categories and all accessible functors. -/
theorem acc_eq_catInfinitySubcategory : acc.{u} = accDirectSubcategory.{u} := by
  ext n σ
  rw [acc, Subfunctor.iSup_obj]
  simp only [Set.mem_iUnion, Subfunctor.iSup_obj]
  rw [accDirectSubcategory, mem_catInfinitySubcategoryOfSpec_iff]
  constructor
  · rintro ⟨κ, _, hσ⟩
    have h := (mem_accKappa_iff κ σ).1 hσ
    exact ⟨fun i ↦ (h.1 i).isAccessible, fun θ ↦ ⟨κ, (h.2 θ).1⟩⟩
  · rintro ⟨hV, hE⟩
    obtain ⟨κ, hκ, hVκ, hEκ⟩ := exists_accKappa_of_simplex σ hV hE
    exact ⟨κ, hκ, (mem_accKappa_iff κ σ).2 ⟨hVκ, hEκ⟩⟩

/-- The inclusion `acc.{u} ↪ largeCatInfinity.{u}` is an inner fibration. -/
theorem innerFibration_acc_ι : InnerFibration acc.{u}.ι := by
  let e : (acc.{u} : SSet.{u + 2}) ≅ (accDirectSubcategory.{u} : SSet.{u + 2}) :=
    Subcomplex.eqToIso acc_eq_catInfinitySubcategory.{u}
  have hComp : acc.{u}.ι = e.hom ≫ accDirectSubcategory.{u}.ι := rfl
  rw [hComp, innerFibration_iff]
  exact innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _)
    ((innerFibration_iff _).1 (innerFibration_catInfinitySubcategoryOfSpec_ι accSpec.{u}))

/-- `Acc` is a quasicategory. -/
instance quasicategory_acc : (acc.{u} : SSet.{u + 2}).Quasicategory :=
  letI := innerFibration_acc_ι.{u}
  quasicategory_of_innerFibration acc.{u}.ι

/-- An `n`-simplex of `largeCatInfinity.{u}` lies in `Acc` if and only if every vertex is an
accessible ∞-category and every edge is an accessible functor. -/
theorem mem_acc_iff {n : SimplexCategoryᵒᵖ} (σ : (largeCatInfinity.{u}).obj n) :
    σ ∈ acc.{u}.obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop,
        IsAccessibleQuasicategory.{u, u + 1}
          (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1) ∧
      (∀ θ : ⦋1⦌ ⟶ n.unop,
        IsAccessibleFunctor.{u, u + 1}
          (catInfinity.edgeFunctor (Edge.mk' (largeCatInfinity.{u}.map θ.op σ)))) := by
  rw [acc_eq_catInfinitySubcategory, accDirectSubcategory, mem_catInfinitySubcategoryOfSpec_iff]
  exact Iff.rfl

/-- The vertices of `Acc` are the accessible ∞-categories. -/
theorem mem_acc_vertex_iff (v : largeCatInfinity.{u} _⦋0⦌) :
    v ∈ acc.{u}.obj (op ⦋0⦌) ↔
      IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv v).1 := by
  rw [acc_eq_catInfinitySubcategory, accDirectSubcategory, mem_catInfinitySubcategoryOfSpec_vertex_iff]
  exact Iff.rfl

/-- The edges of `Acc` are the accessible functors between accessible ∞-categories. -/
theorem mem_acc_edge_iff {x y : largeCatInfinity.{u} _⦋0⦌}
    (e : largeCatInfinity.{u}.Edge x y) :
    e.edge ∈ acc.{u}.obj (op ⦋1⦌) ↔
      IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv x).1 ∧
      IsAccessibleQuasicategory.{u, u + 1} (catInfinity.vertexEquiv y).1 ∧
      IsAccessibleFunctor.{u, u + 1} (catInfinity.edgeFunctor e) := by
  rw [acc_eq_catInfinitySubcategory, accDirectSubcategory, mem_catInfinitySubcategoryOfSpec_edge_iff]
  exact Iff.rfl

/-- `Acc` is replete on objects: if `x ∈ Acc` and `x ≅ y` in `largeCatInfinity.HomotopyCategory`,
then `y ∈ Acc`. -/
theorem mem_acc_vertex_of_iso {x y : largeCatInfinity.{u} _⦋0⦌}
    (hx : x ∈ acc.{u}.obj (op ⦋0⦌))
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    y ∈ acc.{u}.obj (op ⦋0⦌) := by
  obtain ⟨e, he⟩ := homMk_surjective_of_quasicategory iso.hom
  have hIso : IsIso (HomotopyCategory.homMk e) := by rw [he]; infer_instance
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences e).1 hIso
  let := (catInfinity.vertexEquiv x).2
  let := (catInfinity.vertexEquiv y).2
  exact (mem_acc_vertex_iff y).2 (((mem_acc_vertex_iff x).1 hx).of_categoricalEquivalences hCat)

/-- `Acc` is replete on morphisms: every equivalence edge in `largeCatInfinity.{u}` whose source
belongs to `Acc` lies in `Acc`. -/
theorem mem_acc_edge_of_isIso {x y : largeCatInfinity.{u} _⦋0⦌}
    (hx : x ∈ acc.{u}.obj (op ⦋0⦌))
    (e : largeCatInfinity.{u}.Edge x y) (he : IsIso (HomotopyCategory.homMk e)) :
    e.edge ∈ acc.{u}.obj (op ⦋1⦌) := by
  have hy := mem_acc_vertex_of_iso hx (asIso (HomotopyCategory.homMk e))
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences e).1 he
  let := (catInfinity.vertexEquiv y).2
  exact (mem_acc_edge_iff e).2
    ⟨(mem_acc_vertex_iff x).1 hx,
      (mem_acc_vertex_iff y).1 hy,
      IsAccessibleFunctor.of_categoricalEquivalences_of_isAccessible
        ((mem_acc_vertex_iff x).1 hx) hCat⟩

/-- The ordinary homotopy category of `Acc` is equivalent to the subcategory of
`largeCatInfinity.{u}.HomotopyCategory` spanned by accessible ∞-categories and accessible
functors. -/
def acc_homotopyCategory_equiv :
    (acc.{u} : SSet.{u + 2}).HomotopyCategory ≌
      CatInfinityHomotopySubcategory accSpec.{u} := by
  let e : (acc.{u} : SSet.{u + 2}) ≅ (accDirectSubcategory.{u} : SSet.{u + 2}) :=
    Subcomplex.eqToIso acc_eq_catInfinitySubcategory.{u}
  exact (Cat.equivOfIso (SSet.hoFunctor.mapIso e)).trans
    (catInfinitySubcategoryOfSpec_homotopyCategory_equiv accSpec.{u})

private theorem eqToHom_catInfinity_apply {S : CatInfinitySubcategorySpec.{u}}
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    (S.obj (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm C)) ∧
      S.obj (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm D)) ∧
      S.hom (catInfinity.edgeFunctor (catInfinity.edgeOfFunctor f))) ↔
    (S.obj C ∧ S.obj D ∧ S.hom f) := by
  have hAux : ∀ {C' D' : SmallQuasicategory.{u}} (hC : C' = C) (hD : D' = D),
      (S.obj C' ∧ S.obj D' ∧
        S.hom (eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1) hC) ≫ f ≫
          eqToHom (congrArg (fun X : SmallQuasicategory.{u} ↦ X.1) hD.symm))) ↔
      (S.obj C ∧ S.obj D ∧ S.hom f) := by
    rintro _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [catInfinity.edgeFunctor_edgeOfFunctor f]
  exact hAux (catInfinity.vertexEquiv.apply_symm_apply C) (catInfinity.vertexEquiv.apply_symm_apply D)

/-- An explicit functor `f : C.1 ⟶ D.1` defines an edge in `Acc_κ` iff `C` and `D` are
`κ`-accessible and `f` is `κ`-continuous and preserves `κ`-compact objects. -/
theorem mem_accKappa_edgeOfFunctor_iff (κ : Cardinal.{u}) {C D : SmallQuasicategory.{u + 1}}
    (f : C.1 ⟶ D.1) :
    (catInfinity.edgeOfFunctor f).edge ∈ (accKappa.{u} κ).obj (op ⦋1⦌) ↔
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C.1 κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D.1 κ ∧
      IsAccKappaFunctor.{u} κ f := by
  rw [mem_accKappa_edge_iff]
  exact eqToHom_catInfinity_apply (S := accKappaSpec.{u} κ) f

/-- An explicit functor `f : C.1 ⟶ D.1` defines an edge in `Acc` iff `C` and `D` are accessible
and `f` is an accessible functor. -/
theorem mem_acc_edgeOfFunctor_iff {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :
    (catInfinity.edgeOfFunctor f).edge ∈ acc.{u}.obj (op ⦋1⦌) ↔
      IsAccessibleQuasicategory.{u} C.1 ∧
      IsAccessibleQuasicategory.{u} D.1 ∧
      IsAccessibleFunctor.{u, u + 1} f := by
  rw [mem_acc_edge_iff]
  exact eqToHom_catInfinity_apply (S := accSpec.{u}) f

end AccKappaAndAcc

end

end HigherToposTheory
