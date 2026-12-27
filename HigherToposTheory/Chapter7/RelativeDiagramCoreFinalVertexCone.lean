module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import HigherToposTheory.Chapter5.ChosenRelativeNerveClassifyingLimits
public import HigherToposTheory.Chapter7.RelativeDegreeCoreRightFibrationClassifier
public import HigherToposTheory.Chapter7.RelativeDiagramCoreClassifyingPullback
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import all HigherToposTheory.Chapter5.ChosenRelativeNerveClassifyingLimits
import Mathlib.CategoryTheory.EqToHom
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-! The final-vertex square for the opposite standard simplex diagram. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private abbrev finalVertexObj (n : ℕ) : (AsSmall.{u} SimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj ⦋n⦌)

private abbrev finalVertexHom (n : ℕ) :
    finalVertexObj.{u} n ⟶ finalVertexObj.{u} 0 :=
  (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op

private abbrev finalVertexTimeHom : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)

private def finalVertexIndexCone (n : ℕ) :
    PullbackCone
      (show (finalVertexObj.{u} 0, (0 : Fin 2)) ⟶ (finalVertexObj 0, (1 : Fin 2)) from
        (𝟙 _, finalVertexTimeHom))
      (show (finalVertexObj.{u} n, (1 : Fin 2)) ⟶ (finalVertexObj 0, (1 : Fin 2)) from
        (finalVertexHom n, 𝟙 _)) :=
  PullbackCone.mk (W := (finalVertexObj n, (0 : Fin 2))) (finalVertexHom n, 𝟙 _)
    (𝟙 _, finalVertexTimeHom) (by ext <;> simp)

/-- The final-vertex comparison square in the opposite simplex category times the
walking arrow. The apex is `(n, 0)`, and the cospan is
`(0, 0) ⟶ (0, 1) ← (n, 1)`. -/
noncomputable def finalVertexSquareIndex (n : ℕ) :
    WithInitial (AsSmall.{u} WalkingCospan) ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2 :=
  let c := (finalVertexIndexCone.{u} n).whisker (AsSmall.equiv : WalkingCospan ≌ _).inverse
  WithInitial.lift (Z := c.pt) _ c.π.app (fun _ _ f => by
    have h := c.π.naturality f
    change 𝟙 c.pt ≫ _ = _ at h
    rw [Category.id_comp] at h
    exact h.symm)

/-- The standard simplex map induced by the last vertex is right anodyne. -/
theorem rightAnodyneExtensions_stdSimplex_map_lastVertex (n : ℕ) :
    rightAnodyneExtensions
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) := by
  have h : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  rw [h]
  exact rightAnodyneExtensions_stdSimplex_lastVertex n

private theorem cone_heq_of_components
    {J C : Type*} [Category* J] [Category* C] {F G : J ⥤ C}
    {c : Cone F} {d : Cone G} (h : F = G) (hpt : c.pt = d.pt)
    (hπ : ∀ j, HEq (c.π.app j) (d.π.app j)) : HEq c d := by
  subst G
  cases c with
  | mk pt π =>
    cases d with
    | mk pt' π' =>
      dsimp only at hpt hπ
      subst pt'
      have h : π = π' := NatTrans.ext (funext fun j => eq_of_heq (hπ j))
      subst π'
      rfl

private theorem mapPullbackCone_whisker_eq
    {C D J : Type*} [Category* C] [Category* D] [Category* J]
    (F : C ⥤ D) (E : J ⥤ WalkingCospan)
    {W X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} {l : W ⟶ X} {r : W ⟶ Y}
    (w : l ≫ f = r ≫ g)
    {f' : F.obj X ⟶ F.obj Z} {g' : F.obj Y ⟶ F.obj Z}
    {l' : F.obj W ⟶ F.obj X} {r' : F.obj W ⟶ F.obj Y}
    (w' : l' ≫ f' = r' ≫ g')
    (hf : F.map f = f') (hg : F.map g = g') (hl : F.map l = l') (hr : F.map r = r') :
    ∃ h : E ⋙ (cospan f g ⋙ F) = E ⋙ cospan f' g',
      Eq.recOn (motive := fun H _ => Cone H) h ((F.mapCone (PullbackCone.mk l r w)).whisker E) =
        (PullbackCone.mk l' r' w').whisker E := by
  subst f'
  subst g'
  subst l'
  subst r'
  have hd : cospan f g ⋙ F = cospan (F.map f) (F.map g) := by
    refine CategoryTheory.Functor.ext (h_obj := fun j => by rcases j with _ | (_ | _) <;> rfl) ?_
    intro i j a
    change WidePullbackShape.Hom i j at a
    cases a with
    | id =>
      simp
    | term d =>
      cases d <;>
        simp only [Functor.comp_map, cospan_map_inl, cospan_map_inr, eqToHom_refl,
          Category.id_comp, Category.comp_id]
  let h := congrArg (fun H => E ⋙ H) hd
  refine ⟨h, eq_of_heq ((eqRec_heq h _).trans ?_)⟩
  refine cone_heq_of_components (c := (F.mapCone (PullbackCone.mk l r w)).whisker E)
    (d := (PullbackCone.mk (F.map l) (F.map r) w').whisker E) h rfl ?_
  intro d
  change HEq (F.map ((PullbackCone.mk l r w).π.app (E.obj d)))
    ((PullbackCone.mk (F.map l) (F.map r) w').π.app (E.obj d))
  rcases E.obj d with _ | (_ | _)
  · exact heq_of_eq (F.map_comp l f)
  · rfl
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing the original degree-core arrow along the final-vertex square
gives the original pullback cone, with both apex maps and both cospan maps. -/
theorem relativeNerveConeOfWithInitial_finalVertexSquareIndex_eq
    {T Q B : SSet.{u}} {g : T ⟶ Q} {q : Q ⟶ B}
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    (n : ℕ) :
    let η := relativeDiagramCoresRightFibrationMap hg hq hT
    let a := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
    let sq := (CommSq.mk (η.naturality a.op)).map (overOpFunctor B)
    let e : WalkingCospan ≌ AsSmall.{u} WalkingCospan := AsSmall.equiv
    let P := finalVertexSquareIndex n ⋙ relativeDiagramDegreeCoresRightFibrationArrow hg hq hT
    let F := e.inverse ⋙ cospan ((overOpFunctor B).map (η.app (op (Δ[0] : SSet.{u}))))
      ((overOpFunctor B).map ((relativeDiagramCores hq).map a.op))
    ∃ h : WithInitial.incl ⋙ P = F,
      Eq.recOn (motive := fun H _ => Cone H) h (relativeNerveConeOfWithInitial P) =
        (PullbackCone.mk _ _ sq.w).whisker e.inverse := by
  intro η a sq e P F
  let A := relativeDiagramDegreeCoresRightFibrationArrow hg hq hT
  let c := finalVertexIndexCone.{u} n
  change ∃ h : e.inverse ⋙ (_ ⋙ A) = F,
    Eq.recOn (motive := fun H _ => Cone H) h ((A.mapCone c).whisker e.inverse) = _
  refine mapPullbackCone_whisker_eq A e.inverse c.condition sq.w ?_ ?_ ?_ ?_
  · change (relativeDiagramDegreeCoresOverOpposite hT).map (𝟙 (finalVertexObj 0)) ≫
      (overOpFunctor B).map (η.app (op (Δ[0] : SSet.{u}))) = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  · change (overOpFunctor B).map ((relativeDiagramCores hq).map a.op) ≫ 𝟙 _ = _
    exact Category.comp_id _
  · change (overOpFunctor B).map ((relativeDiagramCores hT).map a.op) ≫ 𝟙 _ = _
    exact Category.comp_id _
  · change (relativeDiagramDegreeCoresOverOpposite hT).map (𝟙 (finalVertexObj n)) ≫
      (overOpFunctor B).map (η.app (op (Δ[n] : SSet.{u}))) = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The reindexed original degree-core arrow gives a covariant homotopy-limit
cone, and every vertex, including the apex, is a left fibration. -/
theorem isCovariantHomotopyLimit_finalVertexSquareIndex
    {T Q B : SSet.{u}} {g : T ⟶ Q} {q : Q ⟶ B}
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    (n : ℕ) :
    let P := finalVertexSquareIndex n ⋙ relativeDiagramDegreeCoresRightFibrationArrow hg hq hT
    IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P) ∧
      ∀ d, leftFibrations (P.obj d).hom := by
  intro P
  let c := relativeNerveConeOfWithInitial P
  have transfer {F : AsSmall.{u} WalkingCospan ⥤ Over B.op} {d : Cone F}
      (h : WithInitial.incl ⋙ P = F) (hc : Eq.recOn (motive := fun H _ => Cone H) h c = d)
      (hd : IsCovariantHomotopyLimit d)
      (hV : (∀ j, leftFibrations (F.obj j).hom) ∧ leftFibrations d.pt.hom) :
      IsCovariantHomotopyLimit c ∧ ∀ j, leftFibrations (P.obj j).hom := by
    subst F
    change c = d at hc
    subst d
    refine ⟨hd, fun j => ?_⟩
    cases j with
    | star => exact hV.2
    | of j => exact hV.1 j
  obtain ⟨h, hc⟩ := relativeNerveConeOfWithInitial_finalVertexSquareIndex_eq hg hq hT n
  exact transfer h hc
    (isCovariantHomotopyLimit_op_relativeDiagramCoresRightFibrationMap_of_rightAnodyne hg hq hT
      (rightAnodyneExtensions_stdSimplex_map_lastVertex n))
    (leftFibrations_op_relativeDiagramCoresRightFibrationMap_values hg hq hT
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))))

end HigherToposTheory
