module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter6.DescentToDiscreteObjects
public import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import Mathlib.CategoryTheory.Limits.Types.Filtered
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects

/-!
# Path components of a colimit of spaces

Testing against discrete spaces identifies the components of the given colimit with the
ordinary colimit of the components of its diagram. The cocone maps are induced by the
original cone legs. This also applies to diagrams presented by a quasicategory.
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : SSet.{u + 1}} [K.Quasicategory]

/-- Applying components to the original legs of a cone of spaces gives an ordinary cocone. -/
def spaceComponentsCocone (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :
    Cocone (mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀) where
  pt := spacesπ₀.obj (.mk (colimitConeApex q))
  ι :=
    { app := fun k ↦ spacesπ₀.map (homMk (colimitConeLeg q (HomotopyCategory.objEquiv k)))
      naturality := by
        intro x y f
        induction x using HomotopyCategory.rec with | mk x
        induction y using HomotopyCategory.rec with | mk y
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        change spacesπ₀.map (homMk (e.map (colimitConeDiagram q))) ≫
          spacesπ₀.map (homMk (colimitConeLeg q y)) = spacesπ₀.map (homMk (colimitConeLeg q x)) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp]
        exact congrArg spacesπ₀.map (homMk_map_comp_homMk_colimitConeLeg q e) }

/-- Maps from a space into a discrete space realize exactly the functions from its components. -/
private def discreteHomEquiv (x : spaces.{u} _⦋0⦌) (A : Type u) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk (spaces.ofKan (discreteKan A))) ≃
      (spacesπ₀.obj (.mk x) ⟶ A) :=
  (Equiv.ofBijective _ (bijective_spacesπ₀_map (x := x) (A := A) rfl)).trans
    ((Equiv.arrowCongr (Equiv.refl _) (π₀DiscreteKanEquiv A)).trans TypeCat.homEquiv.symm)

private theorem discreteHomEquiv_comp {x y : spaces.{u} _⦋0⦌} {A : Type u}
    (f : HomotopyCategory.mk x ⟶ .mk y)
    (g : HomotopyCategory.mk y ⟶ .mk (spaces.ofKan (discreteKan A))) :
    discreteHomEquiv x A (f ≫ g) = spacesπ₀.map f ≫ discreteHomEquiv y A g := by
  ext a
  exact congrArg (π₀DiscreteKanEquiv A) (ConcreteCategory.congr_hom (spacesπ₀.map_comp f g) a)

private theorem spaceComponents_exists_desc {q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hq : IsColimitDiagram q) (s : Cocone (mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀)) :
    ∃ f : (spaceComponentsCocone q).pt ⟶ s.pt, ∀ k, (spaceComponentsCocone q).ι.app k ≫ f = s.ι.app k := by
  let t (k : K _⦋0⦌) := (discreteHomEquiv ((colimitConeDiagram q).app (op ⦋0⦌) k) s.pt).symm (s.ι.app (.mk k))
  obtain ⟨χ, hχ⟩ := hq.exists_homMk_colimitConeLeg_comp_eq
    (isTruncatedObject_ofKan_discreteKan s.pt) t (by
      intro k k' e
      apply (discreteHomEquiv _ _).injective
      rw [discreteHomEquiv_comp]
      simpa only [t, Equiv.apply_symm_apply, Functor.comp_map, mapHomotopyCategory_map_homMk]
        using s.w (homMk e))
  refine ⟨discreteHomEquiv _ _ χ, fun k ↦ ?_⟩
  induction k using HomotopyCategory.rec with | mk k
  change spacesπ₀.map (homMk (colimitConeLeg q k)) ≫ _ = _
  rw [← discreteHomEquiv_comp, hχ]
  exact Equiv.apply_symm_apply _ _

/-- Path components take any specified colimit cone of spaces to an ordinary colimit cocone. -/
def isColimit_spaceComponentsCocone {q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (hq : IsColimitDiagram q) :
    IsColimit (spaceComponentsCocone q) where
  desc s := (spaceComponents_exists_desc hq s).choose
  fac s k := (spaceComponents_exists_desc hq s).choose_spec k
  uniq s m hm := by
    let e := discreteHomEquiv (colimitConeApex q) s.pt
    apply e.symm.injective
    obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom (e.symm m)
    obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (e.symm (spaceComponents_exists_desc hq s).choose)
    rw [← ha, ← hb]
    apply hq.homMk_eq_of_isTruncatedObject (isTruncatedObject_ofKan_discreteKan s.pt)
    intro k
    apply (discreteHomEquiv _ _).injective
    rw [discreteHomEquiv_comp, discreteHomEquiv_comp, ha, hb]
    change _ ≫ e (e.symm m) = _ ≫ e (e.symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (hm (.mk k)).trans ((spaceComponents_exists_desc hq s).choose_spec (.mk k)).symm

/-- Every component in a filtered colimit which comes from a map of colimits lifts
after refinement whenever that map is surjective. Both the refinement and the lift
use the legs of the chosen colimit cocones. -/
private theorem exists_refinement_of_surjective {J : Type*} [Category* J] [CategoryTheory.IsFiltered J]
    {A B : J ⥤ Type u} {a : Cocone A} {b : Cocone B} (ha : IsColimit a) (hb : IsColimit b)
    (f : A ⟶ B) (t : a.pt ⟶ b.pt) (ht : Function.Surjective t)
    (comm : ∀ j, a.ι.app j ≫ t = f.app j ≫ b.ι.app j)
    (i : J) (y : B.obj i) :
    ∃ (k : J) (e : i ⟶ k) (x : A.obj k), f.app k x = B.map e y := by
  obtain ⟨v, hv⟩ := ht (b.ι.app i y)
  obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit ha v
  have hxy : b.ι.app j (f.app j x) = b.ι.app i y :=
    (ConcreteCategory.congr_hom (comm j) x).symm.trans hv
  obtain ⟨k, g, e, h⟩ := (Types.FilteredColimit.isColimit_eq_iff B hb).1 hxy
  exact ⟨k, e, A.map g x, (ConcreteCategory.congr_hom (f.naturality g) x).trans h⟩

private abbrev joinApex (K : SSet.{u + 1}) :=
  SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}))

private abbrev apexCast (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :
    HomotopyCategory.mk (colimitConeApex q) ⟶ .mk (q.app (op ⦋0⦌) (joinApex K)) :=
  eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_comp _ _))

omit [K.Quasicategory] in
private theorem leg_comp_apexCast (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    (k : K _⦋0⦌) :
    homMk (colimitConeLeg q k) ≫ apexCast q = homMk ((rightConeEdge k).map q) := by
  have h := LeanFormalizations.Quasicategories.homMk_ofEq ((rightConeEdge k).map q) rfl
    (SSet.yonedaEquiv_comp _ _).symm
  change _ ≫ homMk (colimitConeLeg q k) = _ at h
  rw [eqToHom_refl, Category.id_comp] at h
  rw [h, Category.assoc]
  change _ ≫ (eqToHom _ ≫ eqToHom _) = _
  rw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- If a transformation of filtered colimit cones of spaces is invertible at the cone
point, each component at a specified base vertex lifts through the original transformation
after a single refinement. -/
theorem exists_component_lift_of_isIso_conePoint [CategoryTheory.IsFiltered K.HomotopyCategory]
    {q r : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (φ : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r))
    (ht : IsIso (homMk (functionSpaceEdgeValue φ (SSet.yonedaEquiv (simplicialJoinInr K Δ[0])))))
    (i : K _⦋0⦌) (y : spacesπ₀.obj (.mk ((colimitConeDiagram r).app (op ⦋0⦌) i))) :
    ∃ (k : K _⦋0⦌) (e : Edge i k) (x : spacesπ₀.obj (.mk ((colimitConeDiagram q).app (op ⦋0⦌) k))),
      spacesπ₀.map (homMk (functionSpaceEdgeValue φ ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k))) x =
        spacesπ₀.map (homMk (e.map (colimitConeDiagram r))) y := by
  let inc := simplicialJoinInl K (Δ[0] : SSet.{u + 1})
  let A := mapHomotopyCategory (colimitConeDiagram q) ⋙ spacesπ₀
  let B := mapHomotopyCategory (colimitConeDiagram r) ⋙ spacesπ₀
  let f : A ⟶ B :=
    { app := fun z ↦ spacesπ₀.map (homMk (functionSpaceEdgeValue φ (inc.app (op ⦋0⦌) (HomotopyCategory.objEquiv z))))
      naturality := by
        intro z z' h
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom h
        exact (spacesπ₀.map_comp _ _).symm.trans ((congrArg spacesπ₀.map
          (functionSpaceEdgeValue_naturality φ (e.map inc))).trans (spacesπ₀.map_comp _ _)) }
  let t := apexCast q ≫ homMk (functionSpaceEdgeValue φ (joinApex K)) ≫ inv (apexCast r)
  have comm (j : K.HomotopyCategory) :
      (spaceComponentsCocone q).ι.app j ≫ spacesπ₀.map t = f.app j ≫ (spaceComponentsCocone r).ι.app j := by
    induction j using HomotopyCategory.rec with | mk j
    change spacesπ₀.map (homMk (colimitConeLeg q j)) ≫ spacesπ₀.map t =
      spacesπ₀.map (homMk (functionSpaceEdgeValue φ (inc.app (op ⦋0⦌) j))) ≫ spacesπ₀.map (homMk (colimitConeLeg r j))
    apply (spacesπ₀.map_comp _ _).symm.trans
    refine (congrArg spacesπ₀.map ?_).trans (spacesπ₀.map_comp _ _)
    apply (cancel_mono (apexCast r)).1
    simp only [t, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, leg_comp_apexCast, leg_comp_apexCast]
    exact functionSpaceEdgeValue_naturality φ (rightConeEdge j)
  have : IsIso t := by dsimp only [t]; infer_instance
  obtain ⟨k, g, x, h⟩ := exists_refinement_of_surjective
    (isColimit_spaceComponentsCocone hq) (isColimit_spaceComponentsCocone hr) f (spacesπ₀.map t)
    ((CategoryTheory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso (spacesπ₀.map t)))).2 comm (.mk i) y
  induction k using HomotopyCategory.rec with | mk k
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  exact ⟨k, e, x, h⟩

open CategoryTheory.MonoidalClosed FunctorFilteredColimits

private theorem component_lift_of_restriction [CategoryTheory.IsFiltered K.HomotopyCategory]
    {a b : K ⟶ spaces.{u}} (f : Edge (functionSpaceVertexEquiv _ _ a) (functionSpaceVertexEquiv _ _ b))
    {q r : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}}
    (φ : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r))
    (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (ha : colimitConeDiagram q = a) (hb : colimitConeDiagram r = b)
    (hf : ((pre (simplicialJoinInl K Δ[0])).app spaces).app (op ⦋1⦌) φ.edge = f.edge)
    (ht : IsIso (homMk (functionSpaceEdgeValue φ (joinApex K))))
    (i : K _⦋0⦌) (y : spacesπ₀.obj (.mk (b.app (op ⦋0⦌) i))) :
    ∃ (k : K _⦋0⦌) (e : Edge i k) (x : spacesπ₀.obj (.mk (a.app (op ⦋0⦌) k))),
      spacesπ₀.map (homMk (functionSpaceEdgeValue f k)) x = spacesπ₀.map (homMk (e.map b)) y := by
  subst a b
  obtain ⟨k, e, x, h⟩ := exists_component_lift_of_isIso_conePoint hq hr φ ht i y
  refine ⟨k, e, x, ?_⟩
  have he : functionSpaceEdgeValue f k =
      functionSpaceEdgeValue φ ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k) := by
    apply Edge.ext
    rw [functionSpaceEdgeValue_edge, functionSpaceEdgeValue_edge, ← hf]
    exact congrArg (fun g ↦ g.app (op ⦋1⦌) φ.edge) (evalAtVertex_pre (simplicialJoinInl K Δ[0]) k)
  rw [he]
  exact h

/-- An equivalence on the chosen filtered colimits gives lifts of components after
refinement along actual index edges. The stage map is the component of the specified
transformation, including for diagrams of spaces with higher homotopy. -/
theorem exists_component_lift_of_isIso_spaceColimitFunctor [CategoryTheory.IsFiltered K.HomotopyCategory]
    [FunctorToTypes.Small.{u} K] {a b : K ⟶ spaces.{u}}
    (f : Edge (functionSpaceVertexEquiv _ _ a) (functionSpaceVertexEquiv _ _ b))
    (ht : IsIso (homMk (f.map (spaceColimitFunctor K))))
    (i : K _⦋0⦌) (y : spacesπ₀.obj (.mk (b.app (op ⦋0⦌) i))) :
    ∃ (k : K _⦋0⦌) (e : Edge i k) (x : spacesπ₀.obj (.mk (a.app (op ⦋0⦌) k))),
      spacesπ₀.map (homMk (functionSpaceEdgeValue f k)) x = spacesπ₀.map (homMk (e.map b)) y := by
  let S := spaceColimitDiagramSection K
  let P := S ≫ (colimitDiagrams K spaces).ι
  let d (a : K ⟶ spaces.{u}) := functionSpaceVertexEquiv K spaces.{u} a
  let cone (a : K ⟶ spaces.{u}) := (functionSpaceVertexEquiv _ _).symm (P.app (op ⦋0⦌) (d a))
  have hcone (a) : functionSpaceVertexEquiv _ _ (cone a) = P.app (op ⦋0⦌) (d a) :=
    Equiv.apply_symm_apply _ _
  let φ := (f.map P).ofEq (hcone a).symm (hcone b).symm
  have hbase : P ≫ (pre (simplicialJoinInl K Δ[0])).app spaces = 𝟙 _ := by
    simpa only [P, S, Category.assoc, ← colimitDiagramRestriction_eq] using spaceColimitDiagramSection_restriction K
  have base (a) : colimitConeDiagram (cone a) = a := by
    apply (functionSpaceVertexEquiv _ _).injective
    have h : ((pre (simplicialJoinInl K Δ[0])).app spaces.{u}).app (op ⦋0⦌) (P.app (op ⦋0⦌) (d a)) = d a :=
      congrArg (fun g ↦ g.app (op ⦋0⦌) (d a)) hbase
    rwa [← hcone, functionSpaceVertexEquiv_pre] at h
  have col (a) : IsColimitDiagram (cone a) := by
    have h := (mem_colimitDiagrams_vertex _).1 (S.app (op ⦋0⦌) (d a)).property
    rwa [diagramVertexEquiv_eq] at h
  refine component_lift_of_restriction f φ (col a) (col b) (base a) (base b) ?_ ?_ i y
  · exact congrArg (fun g ↦ g.app (op ⦋1⦌) f.edge) hbase
  · apply isIso_homMk_of_edge_eq (f.map (spaceColimitFunctor K)) _ _ ht
    rw [functionSpaceEdgeValue_edge]
    have hv : joinApex K = coneApex K := by
      change (simplicialJoinInr K Δ[0]).app _ _ = (simplicialJoinInr K Δ[0]).app _ _
      congr 1
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change _ = (evalAtVertex (joinApex K) spaces.{u}).app _ φ.edge
    rw [hv]
    have hc := colimitFunctorFromSection_spaceColimitDiagramSection K
    rw [colimitFunctor_eq_apex] at hc
    exact congrArg (fun g ↦ g.app (op ⦋1⦌) f.edge) hc.symm

end
end HigherToposTheory
