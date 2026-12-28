module

public import HigherToposTheory.Chapter5.FilteredRelativeProbes
import all HigherToposTheory.Chapter5.FilteredRelativeProbes
import all HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import LeanFormalizations.Quasicategories.KanPullbackCospans
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct

/-! The classes of the actual restriction fiber and their ordinary filtered colimit. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.FilteredRelativeProbes

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K L X : SSet.{u}} (i : K ⟶ L) (b : K ⟶ X)

/-- Classes of maps extending the prescribed restriction. -/
abbrev Classes := π₀ (simplicialRestrictionFiber i b)

/-- The class of an original extension. -/
def classOf (a : {a : L ⟶ X // i ≫ a = b}) : Classes i b :=
  π₀.mk (vertex i b a)

theorem classOf_surjective : Function.Surjective (classOf i b) :=
  π₀.mk_surjective.comp (vertex_surjective i b)

private theorem edge_of_component_eq {V : SSet.{u}} [V.KanComplex] {x y : V _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (V.Edge x y) := by
  have heq := (π₀.mk_eq_mk_iff x y).mp h
  clear h
  induction heq with
  | rel _ _ h => exact h
  | refl x => exact ⟨Edge.id x⟩
  | symm _ _ _ ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨inv⟩ := SSet.nonempty_invStruct_of_kanComplex e.edge
    exact ⟨inv.inv.ofEq e.tgt_eq e.src_eq⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨e⟩ := ih₁
    obtain ⟨d⟩ := ih₂
    exact ⟨e.comp d⟩

/-- The strict restriction fiber is Kan for a monomorphism and Kan target. -/
theorem kanComplex_fiber [Mono i] [X.KanComplex] : (simplicialRestrictionFiber i b).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration (pullback.snd ((pre i).app X) (functionSpaceDiagramPoint b)) :=
    kanFibration_pullback_snd _ _
  exact isFibrant_of_fibration (pullback.snd ((pre i).app X) (functionSpaceDiagramPoint b))

private theorem fixed_cylinder_iff_edge (a d : {a : L ⟶ X // i ≫ a = b}) :
    (∃ H : SSet.Homotopy a.val d.val,
      (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = CartesianMonoidalCategory.fst K Δ[1] ≫ b) ↔
      Nonempty ((simplicialRestrictionFiber i b).Edge (vertex i b a) (vertex i b d)) := by
  let P := pullback.fst ((pre i).app X) (functionSpaceDiagramPoint b)
  let point : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  constructor
  · rintro ⟨H, hH⟩
    let h : (Δ[1] : SSet.{u}) ⟶ simplicialRestrictionFiber i b :=
      pullback.lift (curry H.h) point (by
        apply uncurry_injective
        rw [curry_pre_app, uncurry_curry, uncurry_functionSpaceDiagramPoint, hH])
    have he : SSet.yonedaEquiv (h ≫ P) = SSet.yonedaEquiv (curry H.h) :=
      congrArg (SSet.yonedaEquiv (n := ⦋1⦌)) (pullback.lift_fst _ _ _)
    have endpoint (k : Fin 2) (f : {a : L ⟶ X // i ≫ a = b})
        (hf : CartesianMonoidalCategory.lift (𝟙 L)
          (SSet.const (stdSimplex.obj₀Equiv.symm k.rev)) ≫ H.h = f.val) :
        (simplicialRestrictionFiber i b).δ k (SSet.yonedaEquiv h) = vertex i b f := by
      apply fst_vertex_injective
      change P.app (op ⦋0⦌) ((simplicialRestrictionFiber i b).map
        (SimplexCategory.δ k).op (SSet.yonedaEquiv h)) = _
      rw [NatTrans.naturality_apply, ← SSet.yonedaEquiv_comp, he, vertex_fst]
      exact homotopyEdgeEndpoint H.h k f.val hf
    exact ⟨⟨SSet.yonedaEquiv h, endpoint 1 a H.h₀, endpoint 0 d H.h₁⟩⟩
  · rintro ⟨e⟩
    let h := SSet.yonedaEquiv.symm e.edge
    let H := uncurry (h ≫ P)
    have he : SSet.yonedaEquiv (curry H) = (e.map P).edge := by
      simp only [H, curry_uncurry, SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply, Edge.map_edge]
    have h₀ : SSet.ι₀ ≫ H = a.val := by
      apply (functionSpaceVertexEquiv L X).injective
      have eq := homotopyEdgeEndpoint H 1 (SSet.ι₀ ≫ H) rfl
      rw [he, (e.map P).src_eq, vertex_fst] at eq
      exact eq.symm
    have h₁ : SSet.ι₁ ≫ H = d.val := by
      apply (functionSpaceVertexEquiv L X).injective
      have eq := homotopyEdgeEndpoint H 0 (SSet.ι₁ ≫ H) rfl
      rw [he, (e.map P).tgt_eq, vertex_fst] at eq
      exact eq.symm
    refine ⟨simplicialHomotopyOfCylinder H h₀ h₁, ?_⟩
    change (i ▷ (Δ[1] : SSet.{u})) ≫ H = _
    have eq : (h ≫ P) ≫ (pre i).app X = point ≫ functionSpaceDiagramPoint b := by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (h ≫ pullback.snd _ _) point]
    have hm := congrArg uncurry eq
    have hH : curry H = h ≫ P := curry_uncurry _
    rwa [← hH, curry_pre_app, uncurry_curry, uncurry_functionSpaceDiagramPoint] at hm

/-- Equality in the Kan-based class type is exactly a cylinder on the original
maps fixing the given restriction throughout the interval. -/
theorem classOf_eq_iff_fixed_cylinder [Mono i] [X.KanComplex]
    (a d : {a : L ⟶ X // i ≫ a = b}) :
    classOf i b a = classOf i b d ↔
      ∃ H : SSet.Homotopy a.val d.val,
        (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = CartesianMonoidalCategory.fst K Δ[1] ≫ b := by
  let := kanComplex_fiber i b
  exact ⟨fun h ↦ (fixed_cylinder_iff_edge i b a d).2 (edge_of_component_eq h),
    fun h ↦ π₀.sound ((fixed_cylinder_iff_edge i b a d).1 h).some⟩

variable {J : Type v} [Category.{w} J] {F : J ⥤ SSet.{u}} {j : J} (b₀ : K ⟶ F.obj j)
variable {c : Cocone F}

/-- The restriction-fiber class diagram over the stage carrying the boundary. -/
abbrev classDiagram := diagram i b₀ ⋙ π₀Functor

/-- The class of an original map at a stage over the fixed stage. -/
def stageClass (k : Under j) (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    (classDiagram i b₀).obj k :=
  π₀.mk (stageVertex i b₀ k a)

theorem stageClass_eq_iff {k : Under j} (a d : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    stageClass i b₀ k a = stageClass i b₀ k d ↔
      classOf i (b₀ ≫ F.map k.hom) a = classOf i (b₀ ≫ F.map k.hom) d := by
  let e := (π₀Functor.mapIso (stageIso i b₀ k).symm).toEquiv
  change e (classOf i _ a) = e (classOf i _ d) ↔ _
  exact e.injective.eq_iff

theorem classDiagram_map_stageClass {k l : Under j} (s : k ⟶ l)
    (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    (classDiagram i b₀).map s (stageClass i b₀ k a) =
      stageClass i b₀ l ⟨a.val ≫ F.map s.right, by
        rw [← Category.assoc, a.property, Category.assoc, ← F.map_comp, Under.w]⟩ :=
  congrArg π₀.mk (diagram_vertex i b₀ s a)

/-- The cocone of actual maps on the classes with the original colimit restriction. -/
abbrev classCocone (c : Cocone F) := π₀Functor.mapCocone (cocone i b₀ c)

theorem classCocone_stageClass (k : Under j)
    (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom}) :
    (classCocone i b₀ c).ι.app k (stageClass i b₀ k a) =
      classOf i (b₀ ≫ c.ι.app j) ⟨a.val ≫ c.ι.app k.right, by
        rw [← Category.assoc, a.property, Category.assoc, c.w]⟩ :=
  congrArg π₀.mk (cocone_vertex i b₀ k a)

variable [IsFiltered J] [UnivLE.{max v w, u}] [UnivLE.{w, u}] [K.Finite] [L.Finite]

/-- The class cocone is a colimit, with the actual class maps of the original legs. -/
def isColimit_classes (hc : IsColimit c) : IsColimit (classCocone i b₀ c) :=
  isColimit_simplicialComponents (isColimit i b₀ hc)

/-- The ordinary colimit comparison to the classes with the original colimit boundary. -/
def classesColimitIso (hc : IsColimit c) :
    colimit (classDiagram i b₀) ≅ Classes i (b₀ ≫ c.ι.app j) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimit_classes i b₀ hc)

theorem classesColimitIso_leg (hc : IsColimit c) (k : Under j) :
    colimit.ι (classDiagram i b₀) k ≫ (classesColimitIso i b₀ hc).hom =
      (classCocone i b₀ c).ι.app k :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

/-- Equality after the original colimit legs is witnessed by a fixed-side cylinder
at one stage, with the two chosen maps out of the original stage agreeing there. -/
theorem classCocone_eq_iff_exists_common_stage_cylinder (hc : IsColimit c)
    [Mono i] (hKan : ∀ k, (F.obj k).KanComplex)
    {k l : Under j}
    (a : {a : L ⟶ F.obj k.right // i ≫ a = b₀ ≫ F.map k.hom})
    (d : {a : L ⟶ F.obj l.right // i ≫ a = b₀ ≫ F.map l.hom}) :
    (classCocone i b₀ c).ι.app k (stageClass i b₀ k a) =
        (classCocone i b₀ c).ι.app l (stageClass i b₀ l d) ↔
      ∃ (m : Under j) (p : k ⟶ m) (q : l ⟶ m)
        (H : SSet.Homotopy (a.val ≫ F.map p.right) (d.val ≫ F.map q.right)),
        (i ▷ (Δ[1] : SSet.{u})) ≫ H.h =
          CartesianMonoidalCategory.fst K Δ[1] ≫ b₀ ≫ F.map m.hom := by
  rw [Types.FilteredColimit.isColimit_eq_iff _ (isColimit_classes i b₀ hc)]
  constructor
  · rintro ⟨m, p, q, h⟩
    rw [classDiagram_map_stageClass, classDiagram_map_stageClass, stageClass_eq_iff] at h
    let := hKan m.right
    obtain ⟨H, hH⟩ := (classOf_eq_iff_fixed_cylinder i _ _ _).1 h
    exact ⟨m, p, q, H, by simpa only [Category.assoc] using hH⟩
  · rintro ⟨m, p, q, H, hH⟩
    refine ⟨m, p, q, ?_⟩
    rw [classDiagram_map_stageClass, classDiagram_map_stageClass, stageClass_eq_iff]
    let := hKan m.right
    exact (classOf_eq_iff_fixed_cylinder i _ _ _).2
      ⟨H, by simpa only [Category.assoc] using hH⟩

end
end HigherToposTheory.FilteredRelativeProbes
