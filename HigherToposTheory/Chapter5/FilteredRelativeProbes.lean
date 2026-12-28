module

public import HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import all HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-! Strict finite probes with prescribed restrictions in ordinary filtered colimits. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace HigherToposTheory.FilteredRelativeProbes

noncomputable section

variable {K L X : SSet.{u}} (i : K ⟶ L) (b : K ⟶ X)

/-- The vertex of the Book restriction fiber given by an original extension. -/
def vertex (a : {a : L ⟶ X // i ≫ a = b}) : (simplicialRestrictionFiber i b) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (functionSpaceDiagramPoint a.val) (𝟙 Δ[0]) (by
    rw [functionSpaceDiagramPoint_pre, a.property, Category.id_comp]))

private theorem vertex_fst (a : {a : L ⟶ X // i ≫ a = b}) :
    (pullback.fst ((pre i).app X) (functionSpaceDiagramPoint b)).app _
      (vertex i b a) = functionSpaceVertexEquiv L X a.val := by
  rw [vertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact Equiv.apply_symm_apply _ _

private theorem fst_vertex_injective : Function.Injective
    ((pullback.fst ((pre i).app X) (functionSpaceDiagramPoint b)).app (op ⦋0⦌)) := by
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    simpa only [Equiv.apply_symm_apply] using h
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem vertex_injective : Function.Injective (vertex i b) := by
  intro a d h
  apply Subtype.ext
  apply (functionSpaceVertexEquiv L X).injective
  simpa only [vertex_fst] using congrArg
    ((pullback.fst ((pre i).app X) (functionSpaceDiagramPoint b)).app (op ⦋0⦌)) h

theorem vertex_surjective : Function.Surjective (vertex i b) := by
  intro x
  let g := SSet.yonedaEquiv.symm x
  let y := (pullback.fst ((pre i).app X) (functionSpaceDiagramPoint b)).app _ x
  let a := (functionSpaceVertexEquiv L X).symm y
  have h : i ≫ a = b := by
    apply (functionSpaceVertexEquiv K X).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    have eq : g ≫ pullback.fst _ _ ≫ (pre i).app X = functionSpaceDiagramPoint b := by
      rw [pullback.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
    simpa only [g, y, functionSpaceDiagramPoint, SSet.yonedaEquiv_comp,
      NatTrans.comp_app, types_comp_apply, Equiv.apply_symm_apply] using congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) eq
  refine ⟨⟨a, h⟩, fst_vertex_injective i b ?_⟩
  rw [vertex_fst, Equiv.apply_symm_apply]

variable {J : Type v} [Category.{w} J]
variable {F : J ⥤ SSet.{u}} {j : J} (b₀ : K ⟶ F.obj j)
variable {c : Cocone F}

/-- The Book restriction fiber diagram with the original boundary transported along each
arrow out of the chosen stage. -/
def diagram : Under j ⥤ SSet.{u} :=
  simplicialRestrictionFiberDiagram F i j b₀

/-- The pointwise stage in the Book diagram is the strict restriction fiber. -/
def stageIso (k : Under j) : (diagram i b₀).obj k ≅
    simplicialRestrictionFiber i (b₀ ≫ F.map k.hom) :=
  pullbackObjIso (Functor.whiskerLeft (Under.forget j ⋙ F) (pre i))
    (underDiagramPoints F j b₀) k

def coconeLegs (c : Cocone F) : diagram i b₀ ⟶
    (Functor.const (Under j)).obj (simplicialRestrictionFiber i (b₀ ≫ c.ι.app j)) :=
  (simplicialRestrictionFiberCocone F i j b₀ c).ι

/-- Its cocone given by the original simplicial colimit legs. -/
@[expose] def cocone (c : Cocone F) : Cocone (diagram i b₀) where
  pt := simplicialRestrictionFiber i (b₀ ≫ c.ι.app j)
  ι := coconeLegs i b₀ c

/-- The vertex of a stage diagram associated to an original extension. -/
def stageVertex (k : Under j) (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    ((diagram i b₀).obj k) _⦋0⦌ :=
  (stageIso i b₀ k).inv.app _ (vertex i _ a)

theorem stageVertex_injective (k : Under j) : Function.Injective (stageVertex i b₀ k) :=
  ((isIso_iff_bijective _).mp (show IsIso ((stageIso i b₀ k).inv.app (op ⦋0⦌)) by
    infer_instance)).1.comp (vertex_injective i _)

theorem stageVertex_surjective (k : Under j) : Function.Surjective (stageVertex i b₀ k) :=
  ((isIso_iff_bijective _).mp (show IsIso ((stageIso i b₀ k).inv.app (op ⦋0⦌)) by
    infer_instance)).2.comp (vertex_surjective i _)

private theorem cocone_fst (k : Under j) :
    (stageIso i b₀ k).inv ≫ (cocone i b₀ c).ι.app k ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (ihom L).map (c.ι.app k.right) := by
  unfold cocone coconeLegs simplicialRestrictionFiberCocone simplicialPullbackCocone stageIso
  let f := Functor.whiskerLeft (Under.forget j ⋙ F) (pre i)
  let g := underDiagramPoints F j b₀
  change (pullbackObjIso f g k).inv ≫
    pullback.lift ((pullback.fst f g).app k ≫ (ihom L).map (c.ι.app k.right)) _ _ ≫
      pullback.fst ((pre i).app c.pt) (functionSpaceDiagramPoint (b₀ ≫ c.ι.app j)) =
    pullback.fst (f.app k) (g.app k) ≫ _
  rw [pullback.lift_fst, ← Category.assoc, pullbackObjIso_inv_comp_fst]

private theorem diagram_fst {k l : Under j} (s : k ⟶ l) :
    (stageIso i b₀ k).inv ≫ (diagram i b₀).map s ≫ (stageIso i b₀ l).hom ≫
        pullback.fst _ _ = pullback.fst _ _ ≫ (ihom L).map (F.map s.right) := by
  unfold stageIso diagram
  let f := Functor.whiskerLeft (Under.forget j ⋙ F) (pre i)
  let g := underDiagramPoints F j b₀
  change (pullbackObjIso f g k).inv ≫ (pullback f g).map s ≫
    (pullbackObjIso f g l).hom ≫ pullback.fst (f.app l) (g.app l) =
      pullback.fst (f.app k) (g.app k) ≫ _
  rw [pullbackObjIso_hom_comp_fst, (pullback.fst f g).naturality s, ← Category.assoc,
    pullbackObjIso_inv_comp_fst]
  rfl

theorem cocone_vertex (k : Under j) (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    ((cocone i b₀ c).ι.app k).app _ (stageVertex i b₀ k a) =
      vertex i (b₀ ≫ c.ι.app j) ⟨a.val ≫ c.ι.app k.right, by
        rw [← Category.assoc, a.property, Category.assoc, c.w]⟩ := by
  apply fst_vertex_injective
  rw [vertex_fst]
  change (((stageIso i b₀ k).inv ≫ (cocone i b₀ c).ι.app k ≫ pullback.fst _ _).app _)
    (vertex i _ a) = _
  rw [cocone_fst]
  change ((ihom L).map (c.ι.app k.right)).app _ ((pullback.fst ((pre i).app _) (functionSpaceDiagramPoint (b₀ ≫ F.map k.hom))).app _
    (vertex i _ a)) = _
  rw [vertex_fst, functionSpaceVertexEquiv_post]
  rfl

theorem diagram_vertex {k l : Under j} (s : k ⟶ l)
    (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    ((diagram i b₀).map s).app _ (stageVertex i b₀ k a) =
      stageVertex i b₀ l ⟨a.val ≫ F.map s.right, by
        rw [← Category.assoc, a.property, Category.assoc, ← F.map_comp, Under.w]⟩ := by
  apply ((isIso_iff_bijective _).mp (show IsIso ((stageIso i b₀ l).hom.app (op ⦋0⦌)) by
    infer_instance)).1
  have h (x : (simplicialRestrictionFiber i (b₀ ≫ F.map l.hom)) _⦋0⦌) :
      (stageIso i b₀ l).hom.app _ ((stageIso i b₀ l).inv.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (stageIso i b₀ l).inv_hom_id (op ⦋0⦌)) x
  rw [show (stageIso i b₀ l).hom.app _ (stageVertex i b₀ l _) = vertex i _ _ from h _]
  apply fst_vertex_injective
  rw [vertex_fst]
  change (((stageIso i b₀ k).inv ≫ (diagram i b₀).map s ≫ (stageIso i b₀ l).hom ≫
    pullback.fst _ _).app _) (vertex i _ a) = _
  rw [diagram_fst]
  change ((ihom L).map (F.map s.right)).app _ ((pullback.fst ((pre i).app _) (functionSpaceDiagramPoint (b₀ ≫ F.map k.hom))).app _
    (vertex i _ a)) = _
  rw [vertex_fst, functionSpaceVertexEquiv_post]

variable [IsFiltered J] [UnivLE.{max v w, u}] [UnivLE.{w, u}] [K.Finite] [L.Finite]

/-- The Book colimit statement applied to the original restriction fiber cocone. -/
def isColimit (hc : IsColimit c) : IsColimit (cocone i b₀ c) :=
  isColimit_simplicialRestrictionFiberCocone F i j b₀ hc

private abbrev vertices : SSet.{u} ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

/-- A finite family of original simplicial maps factors at a single stage over the
chosen stage, with all restrictions equal to the transported original boundary. -/
theorem exists_factor_family (hc : IsColimit c) {I : Type*} [Finite I]
    (a : I → (L ⟶ c.pt)) (ha : ∀ t, i ≫ a t = b₀ ≫ c.ι.app j) :
    ∃ (k : J) (s : j ⟶ k) (a' : I → (L ⟶ F.obj k)),
      ∀ t, i ≫ a' t = b₀ ≫ F.map s ∧ a' t ≫ c.ι.app k = a t := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let := (isCardinalFiltered_aleph0_iff.{0} (Under j)).2 inferInstance
  obtain ⟨k, y, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT
    Cardinal.aleph0 (isColimitOfPreserves vertices (isColimit i b₀ hc))
    ((hasCardinalLT_aleph0_iff I).2 inferInstance) (fun t ↦ vertex i _ ⟨a t, ha t⟩)
  choose a' ha' using fun t ↦ stageVertex_surjective i b₀ k (y t)
  refine ⟨k.right, k.hom, fun t ↦ (a' t).val, fun t ↦ ⟨(a' t).property, ?_⟩⟩
  have h := hy t
  change ((cocone i b₀ c).ι.app k).app _ (y t) = _ at h
  rw [← ha' t, cocone_vertex] at h
  exact congrArg Subtype.val (vertex_injective i _ h)

omit [UnivLE.{max v w, u}] [UnivLE.{w, u}] in
private theorem exists_eq_family {D : J ⥤ Type u} {d : Cocone D} (hd : IsColimit d)
    {I : Type*} [Finite I] {k l : J} (x : I → D.obj k) (y : I → D.obj l)
    (h : ∀ t, d.ι.app k (x t) = d.ι.app l (y t)) :
    ∃ (m : J) (s : k ⟶ m) (r : l ⟶ m), ∀ t, D.map s (x t) = D.map r (y t) := by
  let k' := IsFiltered.max k l
  let s := IsFiltered.leftToMax k l
  let r := IsFiltered.rightToMax k l
  have eq (t : I) : d.ι.app k' (D.map s (x t)) = d.ι.app k' (D.map r (y t)) :=
    (ConcreteCategory.congr_hom (d.w s) (x t)).trans
      ((h t).trans (ConcreteCategory.congr_hom (d.w r) (y t)).symm)
  choose m f hf using fun t ↦ (Types.FilteredColimit.isColimit_eq_iff' hd _ _).mp (eq t)
  let : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let := (isCardinalFiltered_aleph0_iff.{0} J).2 inferInstance
  obtain ⟨n, g, q, hq⟩ :=
    IsCardinalFiltered.wideSpan f ((hasCardinalLT_aleph0_iff I).2 inferInstance)
  refine ⟨n, s ≫ q, r ≫ q, fun t ↦ ?_⟩
  rw [← hq t, ← Category.assoc, ← Category.assoc]
  simp only [Functor.map_comp, types_comp_apply]
  exact congrArg (D.map (g t)) (hf t)

/-- Colimit equality of finite families is witnessed by actual maps to a common
stage. The two composites out of the chosen stage are literally equal. -/
theorem exists_common_stage_eq_family (hc : IsColimit c) {I : Type*} [Finite I]
    {k l : J} (s : j ⟶ k) (r : j ⟶ l)
    (a : I → (L ⟶ F.obj k)) (d : I → (L ⟶ F.obj l))
    (ha : ∀ t, i ≫ a t = b₀ ≫ F.map s) (hd : ∀ t, i ≫ d t = b₀ ≫ F.map r)
    (he : ∀ t, a t ≫ c.ι.app k = d t ≫ c.ι.app l) :
    ∃ (m : J) (p : k ⟶ m) (q : l ⟶ m), s ≫ p = r ≫ q ∧
      ∀ t, a t ≫ F.map p = d t ≫ F.map q := by
  let a' (t : I) : (vertices.obj ((diagram i b₀).obj (Under.mk s))) :=
    stageVertex i b₀ (Under.mk s) ⟨a t, ha t⟩
  let d' (t : I) : (vertices.obj ((diagram i b₀).obj (Under.mk r))) :=
    stageVertex i b₀ (Under.mk r) ⟨d t, hd t⟩
  have h (t : I) : (vertices.mapCocone (cocone i b₀ c)).ι.app (Under.mk s) (a' t) =
      (vertices.mapCocone (cocone i b₀ c)).ι.app (Under.mk r) (d' t) := by
    change ((cocone i b₀ c).ι.app (Under.mk s)).app _ (a' t) =
      ((cocone i b₀ c).ι.app (Under.mk r)).app _ (d' t)
    dsimp only [a', d']
    rw [cocone_vertex, cocone_vertex]
    exact congrArg (vertex i _) (Subtype.ext (he t))
  obtain ⟨m, p, q, h'⟩ := exists_eq_family
    (isColimitOfPreserves vertices (isColimit i b₀ hc)) a' d' h
  refine ⟨m.right, p.right, q.right, (Under.w p).trans (Under.w q).symm, fun t ↦ ?_⟩
  have e := h' t
  change ((diagram i b₀).map p).app _ (a' t) =
    ((diagram i b₀).map q).app _ (d' t) at e
  dsimp only [a', d'] at e
  rw [diagram_vertex, diagram_vertex] at e
  exact congrArg Subtype.val (stageVertex_injective i b₀ m e)

end
end HigherToposTheory.FilteredRelativeProbes
