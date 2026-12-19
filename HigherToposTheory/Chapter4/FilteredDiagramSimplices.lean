module

public import HigherToposTheory.Chapter4.GrothendieckSimplices
public import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Grothendieck models of filtered simplicial colimits

For each simplex of an ordinary filtered colimit, the category of its
representatives is filtered. Its objects are stages together with simplices
mapping to the given colimit simplex. The Book's comparison from the nerve
of the category of all stage simplices to the colimit is therefore a weak
homotopy equivalence. The finite factorization of a filtered nerve through
a slice is the ordinary case of HTT Lemma 5.3.1.20.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section FilteredNerve

variable {C : Type u} [SmallCategory C]

private abbrev vertexImage {K : SSet.{u}} (f : K ⟶ nerve C) (x : K _⦋0⦌) : C :=
  (f.app (op ⦋0⦌) x).obj 0

private abbrev edgeImage {K : SSet.{u}} (f : K ⟶ nerve C) (x : K _⦋1⦌) : ComposableArrows C 1 :=
  f.app (op ⦋1⦌) x

private theorem vertexImage_restrict {K : SSet.{u}} (f : K ⟶ nerve C)
    (d : SimplexCategory) (x : K.obj (op d)) (j : Fin (d.len + 1)) :
    vertexImage f (K.map (SimplexCategory.const ⦋0⦌ d j).op x) = (f.app (op d) x).obj j := by
  have h := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ d j).op) x
  exact congrArg (fun y : ComposableArrows C 0 ↦ y.obj 0) h

private theorem vertexRestriction_comp {K : SSet.{u}} {d e : SimplexCategory}
    (g : d ⟶ e) (x : K.obj (op e)) (j : Fin (d.len + 1)) :
    K.map (SimplexCategory.const ⦋0⦌ d j).op (K.map g.op x) =
      K.map (SimplexCategory.const ⦋0⦌ e (g.toOrderHom j)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]

private theorem edgeImage_restrict {K : SSet.{u}} (f : K ⟶ nerve C)
    (d : SimplexCategory) (x : K.obj (op d)) (g : ⦋1⦌ ⟶ d) :
    edgeImage f (K.map g.op x) = (SimplexCategory.toCat.map g).toFunctor ⋙ f.app (op d) x :=
  ConcreteCategory.congr_hom (f.naturality g.op) x

private theorem functorMap_congr {D : Type} [SmallCategory D]
    {F G : D ⥤ C} (h : F = G) {a b : D} (f : a ⟶ b) :
    F.map f ≫ eqToHom (congrArg (fun T : D ⥤ C ↦ T.obj b) h) =
      eqToHom (congrArg (fun T : D ⥤ C ↦ T.obj a) h) ≫ G.map f := by
  subst G
  simp

private def EdgeCompatible {K : SSet.{u}} (f : K ⟶ nerve C) {Z : C}
    (leg : ∀ x : K _⦋0⦌, vertexImage f x ⟶ Z)
    : Prop := ∀ x : K _⦋1⦌,
      (edgeImage f x).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
          eqToHom (vertexImage_restrict f ⦋1⦌ x 1).symm ≫
          leg (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op x) =
        eqToHom (vertexImage_restrict f ⦋1⦌ x 0).symm ≫
          leg (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op x)

private def simplexLegs {K : SSet.{u}} (f : K ⟶ nerve C) (Z : C)
    (leg : ∀ x : K _⦋0⦌, vertexImage f x ⟶ Z)

    (edge : EdgeCompatible f leg) (d : SimplexCategory) (x : K.obj (op d)) :
    (show ComposableArrows C d.len from f.app (op d) x) ⟶ (Functor.const _).obj Z :=
  let F : ComposableArrows C d.len := f.app (op d) x
  { app := fun j ↦ eqToHom (vertexImage_restrict f d x j).symm ≫
        leg (K.map (SimplexCategory.const ⦋0⦌ d j).op x)
    naturality := fun {i j} g ↦ by
        let α := SimplexCategory.mkOfLe i j (leOfHom g)
        let y := K.map α.op x
        have hF : edgeImage f y = (SimplexCategory.toCat.map α).toFunctor ⋙ F :=
          edgeImage_restrict f d x α
        have v₀ : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y =
            K.map (SimplexCategory.const ⦋0⦌ d i).op x :=
          vertexRestriction_comp α x 0
        have v₁ : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op y =
            K.map (SimplexCategory.const ⦋0⦌ d j).op x :=
          vertexRestriction_comp α x 1
        let u := eqToHom (vertexImage_restrict f d x i).symm ≫
          leg (K.map (SimplexCategory.const ⦋0⦌ d i).op x)
        let v := eqToHom (vertexImage_restrict f d x j).symm ≫
          leg (K.map (SimplexCategory.const ⦋0⦌ d j).op x)
        let e₀ : (edgeImage f y).obj 0 = F.obj i :=
          congrArg (fun T : ComposableArrows C 1 ↦ T.obj 0) hF
        let e₁ : (edgeImage f y).obj 1 = F.obj j :=
          congrArg (fun T : ComposableArrows C 1 ↦ T.obj 1) hF
        have transportLeg {l l' : K _⦋0⦌} (h : l = l') {A : C}
            (hA : A = vertexImage f l) (hA' : A = vertexImage f l') :
            eqToHom hA ≫ leg l = eqToHom hA' ≫ leg l' := by
          subst l'
          rfl
        have h₀ := transportLeg v₀ (vertexImage_restrict f ⦋1⦌ y 0).symm
          (e₀.trans (vertexImage_restrict f d x i).symm)
        have h₁ := transportLeg v₁ (vertexImage_restrict f ⦋1⦌ y 1).symm
          (e₁.trans (vertexImage_restrict f d x j).symm)
        let m := (edgeImage f y).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
        have hm : m ≫ eqToHom e₁ = eqToHom e₀ ≫ F.map g := by
          exact functorMap_congr hF (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
        change F.map g ≫ v = u ≫ 𝟙 Z
        rw [Category.comp_id]
        apply (cancel_epi (eqToHom e₀)).1
        calc
          _ = (eqToHom e₀ ≫ F.map g) ≫ v := (Category.assoc _ _ _).symm
          _ = (m ≫ eqToHom e₁) ≫ v := congrArg (fun k ↦ k ≫ v) hm.symm
          _ = eqToHom e₀ ≫ u := by
            dsimp only [v, u]
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, ← h₀, ← h₁]
            exact edge y }

private def overLiftSimplex {K : SSet.{u}} (f : K ⟶ nerve C) (Z : C)
    (leg : ∀ x : K _⦋0⦌, vertexImage f x ⟶ Z) (edge : EdgeCompatible f leg)
    (d : SimplexCategory) (x : K.obj (op d)) : ComposableArrows (Over Z) d.len :=
  Over.lift (f.app (op d) x) (simplexLegs f Z leg edge d x)

private theorem overLift_congr {D : Type} [SmallCategory D] {Z : C}
    {F G : D ⥤ C} (h : F = G) (l : F ⟶ (Functor.const D).obj Z) (r : G ⟶ (Functor.const D).obj Z)
    (hleg : ∀ a, HEq (l.app a) (r.app a)) : Over.lift F l = Over.lift G r := by
  subst G
  have e : l = r := NatTrans.ext (funext fun a ↦ eq_of_heq (hleg a))
  subst r
  rfl

private theorem overLift_comp {D E : Type} [SmallCategory D] [SmallCategory E]
    (H : D ⥤ E) (F : E ⥤ C) {Z : C} (l : F ⟶ (Functor.const E).obj Z) :
    H ⋙ Over.lift F l = Over.lift (H ⋙ F) (Functor.whiskerLeft H l) :=
  rfl

private theorem transportLegHEq {K : SSet.{u}} {f : K ⟶ nerve C} {Z : C}
    (leg : ∀ x : K _⦋0⦌, vertexImage f x ⟶ Z) {x y : K _⦋0⦌} (h : x = y)
    {A B : C} (hA : A = vertexImage f x) (hB : B = vertexImage f y) :
    HEq (eqToHom hA ≫ leg x) (eqToHom hB ≫ leg y) := by
  subst y A B
  rfl

private theorem exists_finiteNerveOverLift [CategoryTheory.IsFiltered C] {K : SSet.{u}} [K.Finite]
    (f : K ⟶ nerve C) : ∃ (Z : C) (g : K ⟶ nerve (Over Z)), g ≫ nerveMap (Over.forget Z) = f := by
  classical
  let := Fintype.ofFinite (K _⦋0⦌)
  let := Fintype.ofFinite (K _⦋1⦌)
  let O := Finset.univ.image (vertexImage f)
  let start (x : K _⦋1⦌) := K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op x
  let finish (x : K _⦋1⦌) := K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op x
  have mem₀ (x : K _⦋0⦌) : vertexImage f x ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let arrows (x : K _⦋1⦌) :
      Σ' (a b : C) (_ : a ∈ O) (_ : b ∈ O), a ⟶ b :=
    ⟨vertexImage f (start x), vertexImage f (finish x), mem₀ _, mem₀ _,
      eqToHom (vertexImage_restrict f ⦋1⦌ x 0) ≫
        (edgeImage f x).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
        eqToHom (vertexImage_restrict f ⦋1⦌ x 1).symm⟩
  let H := Finset.univ.image arrows
  obtain ⟨Z, T, hT⟩ := IsFiltered.sup_exists O H
  let leg (x : K _⦋0⦌) := T (mem₀ x)
  have hEdge (x : K _⦋1⦌) :
      (edgeImage f x).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
          eqToHom (vertexImage_restrict f ⦋1⦌ x 1).symm ≫ leg (finish x) =
        eqToHom (vertexImage_restrict f ⦋1⦌ x 0).symm ≫ leg (start x) := by
    have h := hT (mem₀ (start x)) (mem₀ (finish x)) (Finset.mem_image_of_mem arrows (Finset.mem_univ x))
    dsimp only [arrows] at h
    apply (cancel_epi (eqToHom (vertexImage_restrict f ⦋1⦌ x 0))).1
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h
  let g : K ⟶ nerve (Over Z) :=
    { app d := ↾overLiftSimplex f Z leg hEdge d.unop
      naturality {d e} α := by
        apply ConcreteCategory.hom_ext
        intro x
        let H := (SimplexCategory.toCat.map α.unop).toFunctor
        have hF : f.app e (K.map α x) = H ⋙ f.app d x :=
          ConcreteCategory.congr_hom (f.naturality α) x
        change overLiftSimplex f Z leg hEdge e.unop (K.map α x) =
          H ⋙ overLiftSimplex f Z leg hEdge d.unop x
        let l := simplexLegs f Z leg hEdge e.unop (K.map α x)
        let r := simplexLegs f Z leg hEdge d.unop x
        have hc : Over.lift (f.app e (K.map α x)) l =
            Over.lift (H ⋙ f.app d x) (Functor.whiskerLeft H r) :=
          overLift_congr hF l (Functor.whiskerLeft H r) (fun j ↦
            transportLegHEq leg (vertexRestriction_comp α.unop x j) _ _)
        exact hc.trans (overLift_comp H (f.app d x) r).symm
        }
  refine ⟨Z, g, ?_⟩
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The nerve of an ordinary small filtered category is weakly contractible.
A finite simplicial diagram lifts to an ordinary slice by taking a cocone
on the finite set of its vertices and edges. -/
theorem isWeaklyContractible_nerve_of_isFiltered [CategoryTheory.IsFiltered C] :
    IsWeaklyContractible (nerve C) := by
  apply isWeaklyContractible_of_finite_factorization
  intro A hA
  let := hA
  obtain ⟨Z, g, hg⟩ := exists_finiteNerveOverLift A.ι
  exact ⟨nerve (Over Z), g, nerveMap (Over.forget Z),
    isWeaklyContractible_nerve_of_isTerminal Over.mkIdTerminal, hg⟩

end FilteredNerve

section FilteredColimit

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
variable {F : J ⥤ SSet.{u}} {c : Cocone F}

private abbrev degreeEvaluation (n : ℕ) := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)

/-- The category of stage representatives of a simplex of a filtered colimit is
filtered. The maps in the fiber keep the standard simplex fixed. -/
theorem isFiltered_comparisonFiber_of_isColimit (hc : IsColimit c) {n : ℕ}
    (z : (Δ[n] : SSet.{u}) ⟶ c.pt) : CategoryTheory.IsFiltered (ComparisonFiber c.ι z) := by
  let E := degreeEvaluation.{u} n
  let h := isColimitOfPreserves E hc
  refine
    { cocone_objs := ?_
      cocone_maps := ?_
      nonempty := ?_ }
  · intro a b
    have he : (E.mapCocone c).ι.app a.obj (SSet.yonedaEquiv a.val.1) =
        (E.mapCocone c).ι.app b.obj (SSet.yonedaEquiv b.val.1) := by
      change (c.ι.app a.obj).app (op ⦋n⦌) (SSet.yonedaEquiv a.val.1) =
        (c.ι.app b.obj).app (op ⦋n⦌) (SSet.yonedaEquiv b.val.1)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, a.val.2, b.val.2]
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h).1 he
    let x := comparisonFiberMap c.ι z f a.val
    refine ⟨(comparisonFiberFunctor c.ι z).elementsMk k x, ⟨f, rfl⟩, ⟨g, ?_⟩, trivial⟩
    apply Subtype.ext
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (b.val.1 ≫ F.map g) = SSet.yonedaEquiv (a.val.1 ≫ F.map f)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact hfg.symm
  · intro a b f g
    let k := IsFiltered.coeq f.hom g.hom
    let t := IsFiltered.coeqHom f.hom g.hom
    let x := comparisonFiberMap c.ι z t b.val
    refine ⟨(comparisonFiberFunctor c.ι z).elementsMk k x, ⟨t, rfl⟩, ?_⟩
    apply Functor.Elements.Hom.ext
    exact IsFiltered.coeq_condition f.hom g.hom
  · obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit h (SSet.yonedaEquiv z)
    let σ := SSet.yonedaEquiv.symm x
    have hσ : σ ≫ c.ι.app j = z := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hx
    exact ⟨(comparisonFiberFunctor c.ι z).elementsMk j ⟨σ, hσ⟩⟩

/-- For an actual filtered colimit cocone the nerve of the comparison of simplex
categories is cofinal. -/
theorem isCofinal_nerveMap_diagramSimplicesComparison_of_isColimit (hc : IsColimit c) :
    IsCofinal (nerveMap (diagramSimplicesComparison c.ι)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro z
  apply (isWeaklyContractible_nerve_structuredArrow_diagramSimplicesComparison_iff c.ι z.simplex).2
  let := isFiltered_comparisonFiber_of_isColimit hc z.simplex
  exact isWeaklyContractible_nerve_of_isFiltered

/-- The actual map from the Grothendieck model to the filtered colimit is itself cofinal. -/
theorem isCofinal_diagramSimplicesLastVertex_of_isColimit (hc : IsColimit c) :
    IsCofinal (diagramSimplicesLastVertex c.ι) :=
  (isCofinal_nerveMap_diagramSimplicesComparison_of_isColimit hc).comp
    (isCofinal_categoryOfSimplicesLastVertex c.pt)

/-- For a filtered diagram the Grothendieck model maps by a geometric weak equivalence to the
vertex of the actual colimit cocone. -/
theorem simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex_of_isColimit
    (hc : IsColimit c) : simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex c.ι) := by
  apply simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex
  intro n z
  let := isFiltered_comparisonFiber_of_isColimit hc z
  exact isWeaklyContractible_nerve_of_isFiltered

end FilteredColimit

end

end HigherToposTheory
