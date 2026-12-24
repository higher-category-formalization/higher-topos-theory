module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter6.LTopPushouts
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.SelfProductSquares
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Edges of `LTop`

An inverse image functor `f : X ⟶ Y` between ∞-topoi gives an edge `lTopEdge` of `LTop`.

- `vertexEquiv_lTopVertex`, `lTopEdgeFunctor_lTopEdge`: the underlying ∞-category of the vertex
  `lTopVertex X` is `X`, and the underlying functor of the edge `lTopEdge` of `f` is `f`. Every edge
  of `LTop` between such vertices is of this form (`lTopEdge_lTopEdgeFunctor`).
- `areHomotopic_of_homMk_lTopEdge_eq`: edges with the same class in the homotopy category have
  equivalent functors.
- `isSquareWithSides_lTopSquare`: the sides of the square given by a commutative square of functors.
- `homMk_lTopEdge_comp`: composition in the homotopy category of `LTop` is composition of functors.
- `isIso_homMk_lTopEdge`: a functor `t` with a strict section is an equivalence of `LTop` if
  restriction along `t` is an equivalence of ∞-categories of inverse image functors.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

section Nerve

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- A morphism `t` with a strict section `s` is an equivalence in the coherent nerve if composition
with `t` is a homotopy equivalence of mapping spaces to the source of `t`. -/
theorem isIso_homMk_simplicialNerveEdge_of_section {X Y : C} (t : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ t = 𝟙 Y)
    (h : HasSimplicialHomotopyInverse (eHomWhiskerRight SSet.{u} t X)) :
    IsIso (homMk (simplicialNerveEdge t)) := by
  obtain ⟨p, -, ⟨H⟩⟩ := h
  let x : (X ⟶[SSet.{u}] X) _⦋0⦌ := (eHomEquiv SSet.{u} (𝟙 X)).app (op ⦋0⦌) PUnit.unit
  let r : Y ⟶ X := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm (p.app (op ⦋0⦌) x))
  have hr : (eHomEquiv SSet.{u} r).app (op ⦋0⦌) PUnit.unit = p.app (op ⦋0⦌) x := by
    rw [Equiv.apply_symm_apply]
    exact (SSet.unitHomEquiv _).apply_symm_apply _
  have htr : (eHomEquiv SSet.{u} (t ≫ r)).app (op ⦋0⦌) PUnit.unit =
      (p ≫ eHomWhiskerRight SSet.{u} t X).app (op ⦋0⦌) x := by
    have h : eHomEquiv SSet.{u} (t ≫ r) = eHomEquiv SSet.{u} r ≫ eHomWhiskerRight SSet.{u} t X := by
      rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
        Category.assoc]
    exact (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) PUnit.unit).trans
      (congrArg ((eHomWhiskerRight SSet.{u} t X).app (op ⦋0⦌)) hr)
  have e : Edge ((eHomEquiv SSet.{u} (t ≫ r)).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u} (𝟙 X)).app (op ⦋0⦌) PUnit.unit) := by
    refine Edge.ofEq ?_ htr.symm rfl
    exact SliceClassification.homEdge H x
  have h₁ : homMk (simplicialNerveEdge t) ≫ homMk (simplicialNerveEdge r) =
      𝟙 (HomotopyCategory.mk (simplicialNerveVertex X)) := by
    rw [homMk_simplicialNerveEdge_comp, homMk_simplicialNerveEdge_eq_of_edge e,
      simplicialNerveEdge_id, HomotopyCategory.homMk_id]
  have h₂ : homMk (simplicialNerveEdge s) ≫ homMk (simplicialNerveEdge t) =
      𝟙 (HomotopyCategory.mk (simplicialNerveVertex Y)) := by
    rw [homMk_simplicialNerveEdge_comp, hs, simplicialNerveEdge_id, HomotopyCategory.homMk_id]
  have h₃ : homMk (simplicialNerveEdge s) = homMk (simplicialNerveEdge r) := by
    rw [← Category.comp_id (homMk (simplicialNerveEdge s)), ← h₁, ← Category.assoc, h₂,
      Category.id_comp]
  exact ⟨homMk (simplicialNerveEdge r), h₁, h₃ ▸ h₂⟩

/-- The sides of the square in the coherent nerve given by a commutative square of morphisms. -/
theorem isSquareWithSides_commSquareDiagram {p a b s : C} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ s}
    {g : b ⟶ s} (w : fst ≫ f = snd ≫ g) :
    IsSquareWithSides (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram fst snd f g w) ≫
        ordinaryToSimplicialNerve C)
      (simplicialNerveEdge fst) (simplicialNerveEdge snd) (simplicialNerveEdge f)
      (simplicialNerveEdge g) := by
  have side {i j k l : Fin 2} (hik : i ≤ k) (hjl : j ≤ l)
      (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (ht : SSet.yonedaEquiv t = squareTensorEdge i j k l hik hjl)
      (φ : (⟨(i, j)⟩ : SquarePoset.{u}) ⟶ ⟨(k, l)⟩) {x y : C} (q : x ⟶ y)
      (hq : ComposableArrows.mk₁ φ ⋙ commSquareDiagram fst snd f g w = ComposableArrows.mk₁ q) :
      SSet.yonedaEquiv.symm (simplicialNerveEdge q).edge =
        t ≫ squareIsoNerve.hom ≫ nerveMap (commSquareDiagram fst snd f g w) ≫
          ordinaryToSimplicialNerve C := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, ht]
    refine congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (hq.symm.trans ?_)
    refine congrArg (· ⋙ commSquareDiagram fst snd f g w) ?_
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hdeg (i : Fin 2) : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) :
      (Δ[1] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.edge 1 i i le_rfl := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases i <;> fin_cases k <;> rfl
  have hid : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) =
      stdSimplex.edge 1 0 1 (by decide) := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  let φ₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  have id_eq {x y : C} (q : x ⟶ y) : q = eqToHom rfl ≫ q ≫ eqToHom rfl :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨side (i := 0) (j := 0) (k := 1) (l := 0) (by decide) (by decide) _ ?_ φ₁ fst ?_,
    side (i := 0) (j := 0) (k := 0) (l := 1) (by decide) (by decide) _ ?_ φ₂ snd ?_,
    side (i := 1) (j := 0) (k := 1) (l := 1) (by decide) (by decide) _ ?_ φ₃ f ?_,
    side (i := 0) (j := 1) (k := 1) (l := 1) (by decide) (by decide) _ ?_ φ₄ g ?_⟩
  · exact Prod.ext hid (hdeg 0)
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₁ fst snd f g w φ₁).trans (id_eq fst))
  · exact Prod.ext (hdeg 0) hid
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₂ fst snd f g w φ₂).trans (id_eq snd))
  · exact Prod.ext (hdeg 1) hid
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₃ fst snd f g w φ₃).trans (id_eq f))
  · exact Prod.ext hid (hdeg 1)
  · exact ComposableArrows.ext₁ rfl rfl
      ((commSquareDiagram_map₄ fst snd f g w φ₄).trans (id_eq g))

end Nerve

/-- The vertex of `LTop` given by an ∞-topos. -/
def lTopVertex (X : LTopStrict.{u}) : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  lTopNerveIso.hom.app (op ⦋0⦌) (simplicialNerveVertex X)

/-- The edge of `LTop` given by an inverse image functor. -/
def lTopEdge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f) :
    Edge (lTopVertex X) (lTopVertex Y) :=
  (simplicialNerveEdge (LTopStrict.hom hf)).map lTopNerveIso.hom

/-- The vertex of `LTop` given by an ∞-topos `X` is the vertex `X` of the ∞-category of large
∞-categories. -/
theorem vertexEquiv_lTopVertex (X : LTopStrict.{u}) :
    catInfinity.vertexEquiv (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex X)) = X.val := by
  have h : LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex X) =
      (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        (simplicialNerveVertex X) :=
    ConcreteCategory.congr_hom (congr_app lTopNerveIso_hom_ι (op ⦋0⦌)) (simplicialNerveVertex X)
  rw [h]
  exact coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u + 1}) _

private theorem lTopEdge_ι_edge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) : ((lTopEdge hf).map LTop.{u}.ι).edge =
      (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion).app (op ⦋1⦌)
        (simplicialNerveEdge (LTopStrict.hom hf)).edge :=
  ConcreteCategory.congr_hom (congr_app lTopNerveIso_hom_ι (op ⦋1⦌))
    (simplicialNerveEdge (LTopStrict.hom hf)).edge

private theorem coherentEdge_property {X Y : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Y)) :
    coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫
        SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge)) = X.val ∧
    coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫
        SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge)) = Y.val := by
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact ⟨(congrArg _ (e.map LTop.{u}.ι).src_eq).trans (vertexEquiv_lTopVertex X),
    (congrArg _ (e.map LTop.{u}.ι).tgt_eq).trans (vertexEquiv_lTopVertex Y)⟩

/-- The functor underlying an edge of `LTop` between the vertices given by `X` and `Y`. -/
def lTopEdgeFunctor {X Y : LTopStrict.{u}} (e : Edge (lTopVertex X) (lTopVertex Y)) :
    X.val.1 ⟶ Y.val.1 :=
  catInfinity.edgeEquiv X.val Y.val
    ⟨SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge, coherentEdge_property e⟩

private theorem coherentNerveEdgeEquiv_vertex {C : SmallSimplicialCategory.{u}} {x y : C}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) (h : _ ∧ _)
    (s : (simplicialNerveFunctor.obj C) _⦋1⦌) (hs : SSet.yonedaEquiv f = s)
    (hx : EnrichedFunctor.obj s coherentIntervalSource = x)
    (hy : EnrichedFunctor.obj s coherentIntervalTarget = y) :
    coherentNerveEdgeEquiv x y ⟨f, h⟩ = SSet.unitHomEquiv _ (eHomEquiv SSet.{u}
      (thickenedIntervalPath.{u}) ≫ RightMappingComparison.homMap s hx hy) := by
  subst hs hx hy
  rw [coherentNerveEdgeEquiv_apply]
  have hs : Subsingleton
      (𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :=
    ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
      (CartesianMonoidalCategory.toUnit_unique _ _)⟩
  exact congrArg (fun g ↦ SSet.unitHomEquiv _ (g ≫ _)) (hs.elim _ _)

private theorem thickenedIntervalPath_lTopEdge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    eHomEquiv SSet.{u + 2} (thickenedIntervalPath.{u + 2}) ≫ EnrichedFunctor.map
      (show EnrichedFunctor SSet.{u + 2} _ _ from (simplicialNerveEdge (LTopStrict.hom hf)).edge)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = lTopArrow hf := by
  refine (eHomEquiv_thickeningFunctorHom (C := LTopStrict.{u}) _ _).symm.trans ?_
  refine Eq.trans ?_ (LTopStrict.eHomEquiv_hom hf)
  exact congrArg (eHomEquiv SSet.{u + 2})
    (simplicialNerveEdgeHom_ordinaryToSimplicialNerve (LTopStrict.hom hf))

private theorem homMap_inclusion {C : SmallSimplicialCategory.{u}} (S : SimplicialSubcategory C)
    (s : (simplicialNerveFunctor.obj S.toSimplicialCategory) _⦋1⦌)
    (g : 𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :
    g ≫ RightMappingComparison.homMap ((simplicialNerveFunctor.map S.inclusion).app (op ⦋1⦌) s)
        rfl rfl =
      (g ≫ EnrichedFunctor.map s coherentIntervalSource coherentIntervalTarget) ≫
        S.inclusion.map (EnrichedFunctor.obj s coherentIntervalSource)
          (EnrichedFunctor.obj s coherentIntervalTarget) :=
  (congrArg (g ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm

/-- The functor underlying the edge `lTopEdge hf` is `f`. -/
@[simp]
theorem lTopEdgeFunctor_lTopEdge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) : lTopEdgeFunctor (lTopEdge hf) = f := by
  have h₀ := coherentNerveEdgeEquiv_vertex (C := catInfinitySimplicial.{u + 1})
    (SSet.yonedaEquiv.symm ((lTopEdge hf).map LTop.{u}.ι).edge)
    (coherentEdge_property (lTopEdge hf)) _
    ((Equiv.apply_symm_apply _ _).trans (lTopEdge_ι_edge hf)) rfl rfl
  have h₂ := (congrArg (· ≫ lTopSubcategory.{u}.inclusion.map X Y)
    (thickenedIntervalPath_lTopEdge hf)).trans (lTopArrow_ι hf)
  have h₃ := h₀.trans (congrArg (SSet.unitHomEquiv _) ((homMap_inclusion
    lTopSubcategory.{u} (simplicialNerveEdge (LTopStrict.hom hf)).edge _).trans h₂))
  exact (congrArg (catInfinity.homVertexEquiv X.val Y.val) h₃).trans
    ((catInfinity.homVertexEquiv X.val Y.val).apply_symm_apply f)

private theorem lTopEdgeFunctor_injective {X Y : LTopStrict.{u}} :
    Function.Injective (lTopEdgeFunctor (X := X) (Y := Y)) := by
  intro e e' h
  have h₁ := congrArg Subtype.val ((catInfinity.edgeEquiv X.val Y.val).injective h)
  have h₂ : (e.map LTop.{u}.ι).edge = (e'.map LTop.{u}.ι).edge :=
    SSet.yonedaEquiv.symm.injective h₁
  exact Edge.ext (Subtype.ext h₂)

/-- The functor underlying an edge of `LTop` is an inverse image functor. -/
theorem isInverseImageFunctor_lTopEdgeFunctor {X Y : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Y)) : IsInverseImageFunctor (lTopEdgeFunctor e) := by
  have := Y.val.2
  refine (isInverseImageFunctor_iff_isLTopMorphism X.property _).2 ?_
  have h : (e.map LTop.{u}.ι).edge ∈ (Subcomplex.range (simplicialNerveFunctor.map
      lTopSubcategory.{u}.inclusion)).obj (op ⦋1⦌) := by
    rw [range_nerve_lTopInclusion]
    exact e.edge.property
  have h₁ := (lTopSubcategory.{u}.mem_range_nerve_inclusion_iff _).1 h
  refine (lTopSubcategory.{u}.isArrow_iff (x := X.val) (y := Y.val)
    ⟨SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge, coherentEdge_property e⟩).1 ?_
  have h₂ := h₁.2 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id, ← Equiv.apply_symm_apply SSet.yonedaEquiv
    (e.map LTop.{u}.ι).edge] at h₂

/-- Every edge of `LTop` between the vertices given by `X` and `Y` comes from its functor. -/
@[simp]
theorem lTopEdge_lTopEdgeFunctor {X Y : LTopStrict.{u}} (e : Edge (lTopVertex X) (lTopVertex Y)) :
    lTopEdge (isInverseImageFunctor_lTopEdgeFunctor e) = e :=
  lTopEdgeFunctor_injective (lTopEdgeFunctor_lTopEdge _)

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} {e e' : Edge x y}
    {a a' : Edge x' y'} (h₁ : e.edge = a.edge) (h₂ : e'.edge = a'.edge)
    (h : homMk e = homMk e') : homMk a = homMk a' := by
  obtain rfl : x = x' := by rw [← e.src_eq, h₁, a.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h₁, a.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact h

/-- Edges of `LTop` with the same class in the homotopy category have equivalent functors. -/
theorem areHomotopic_lTopEdgeFunctor {X Y : LTopStrict.{u}}
    {e e' : Edge (lTopVertex X) (lTopVertex Y)} (h : homMk e = homMk e') :
    AreHomotopic (lTopEdgeFunctor e) (lTopEdgeFunctor e') := by
  refine areHomotopic_of_catInfinity_homMk_eq ?_
  have h₁ := congrArg (mapHomotopyCategory LTop.{u}.ι).map h
  exact homMk_eq_of_edge_eq (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm h₁

/-- Inverse image functors whose edges have the same class in the homotopy category of `LTop` are
equivalent. -/
theorem areHomotopic_of_homMk_lTopEdge_eq {X Y : LTopStrict.{u}} {f g : X.val.1 ⟶ Y.val.1}
    {hf : IsInverseImageFunctor f} {hg : IsInverseImageFunctor g}
    (h : homMk (lTopEdge hf) = homMk (lTopEdge hg)) : AreHomotopic f g := by
  have h' := areHomotopic_lTopEdgeFunctor h
  rwa [lTopEdgeFunctor_lTopEdge, lTopEdgeFunctor_lTopEdge] at h'

/-- The four sides of the square in `LTop` given by a strictly commutative square of functors. -/
theorem isSquareWithSides_lTopSquare {X Y M D : LTopStrict.{u}} {g : X.val.1 ⟶ Y.val.1}
    {i : X.val.1 ⟶ M.val.1} {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r)
    (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    IsSquareWithSides (lTopSquare hg hi hr hk w) (lTopEdge hg) (lTopEdge hi) (lTopEdge hr)
      (lTopEdge hk) := by
  have key {T A B : SSet.{u + 2}} {a b : A _⦋0⦌} {e : Edge a b} {t : (Δ[1] : SSet.{u + 2}) ⟶ T}
      {s : T ⟶ A} (h : SSet.yonedaEquiv.symm e.edge = t ≫ s) (F : A ⟶ B) :
      SSet.yonedaEquiv.symm (e.map F).edge = t ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have h := isSquareWithSides_commSquareDiagram (C := LTopStrict.{u})
    (fst := LTopStrict.hom hg) (snd := LTopStrict.hom hi) (f := LTopStrict.hom hr)
    (g := LTopStrict.hom hk) (by
      rw [LTopStrict.hom_comp, LTopStrict.hom_comp]
      simp only [w])
  exact ⟨key h.left _, key h.top _, key h.bottom _, key h.right _⟩

theorem homMk_lTopEdge_comp {X Y Z : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    {g : Y.val.1 ⟶ Z.val.1} (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g) :
    homMk (lTopEdge hf) ≫ homMk (lTopEdge hg) =
      homMk (lTopEdge (X := X) (Y := Z) (hf.comp hg)) := by
  have h := congrArg (mapHomotopyCategory lTopNerveIso.{u}.hom).map
    (homMk_simplicialNerveEdge_comp (LTopStrict.hom hf) (LTopStrict.hom hg))
  rw [LTopStrict.hom_comp] at h
  exact (Functor.map_comp _ _ _).symm.trans h

private theorem categoricalEquivalences_of_isos {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {a : A ≅ A'} {b : B ≅ B'} (h : f ≫ b.hom = a.hom ≫ f') (hf : categoricalEquivalences f') :
    categoricalEquivalences f := by
  rw [show f = a.hom ≫ f' ≫ b.inv by rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _))

private theorem hasSimplicialHomotopyInverse_of_kanComplex {A B : SSet.{u}} (_ : A.KanComplex)
    (_ : B.KanComplex) {f : A ⟶ B} (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hf

/-- An inverse image functor `t` with a strict section is an equivalence of `LTop` if composition
with `t` is an equivalence of the ∞-categories of inverse image functors to the source of `t`. -/
theorem isIso_homMk_lTopEdge {X Y : LTopStrict.{u}} {t : X.val.1 ⟶ Y.val.1}
    (ht : IsInverseImageFunctor t) {s : Y.val.1 ⟶ X.val.1} (hs : IsInverseImageFunctor s)
    (hst : s ≫ t = 𝟙 _) (h : categoricalEquivalences (inverseImageRestriction ht X.val.1)) :
    IsIso (homMk (lTopEdge ht)) := by
  have := X.val.2
  have := quasicategory_inverseImageFunctors X.val.1 X.val.1
  have := quasicategory_inverseImageFunctors Y.val.1 X.val.1
  have := kanComplex_inverseImageCore X.val.1 X.val.1
  have := kanComplex_inverseImageCore Y.val.1 X.val.1
  have hcore : categoricalEquivalences (inverseImageCoreRestriction ht X.val.1) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences h)
  have hc : categoricalEquivalences (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom ht) X) :=
    categoricalEquivalences_of_isos (LTopStrict.eHomWhiskerRight_hom ht X)
      (categoricalEquivalences_uliftFunctor_map hcore)
  have hst' : LTopStrict.hom hs ≫ LTopStrict.hom ht = 𝟙 Y := by
    rw [LTopStrict.hom_comp, ← LTopStrict.hom_id Y (hst ▸ hs.comp ht)]
    simp only [hst]
  have hi := isIso_homMk_simplicialNerveEdge_of_section _ _ hst'
    (hasSimplicialHomotopyInverse_of_kanComplex (kanComplex_lTopSimplicial_hom Y X)
      (kanComplex_lTopSimplicial_hom X X) hc)
  exact @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory lTopNerveIso.{u}.hom)
    (homMk (simplicialNerveEdge (LTopStrict.hom ht))) hi

end

end HigherToposTheory
