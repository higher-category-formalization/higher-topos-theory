module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.SourceTetrahedronSquare
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Evaluate the actual source tetrahedron at the literal starting point.
The class of the forward paths composes, and the prescribed trace is retained. -/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev movePoint {A B : KanCat.{u}} (h : A = B) (x : A.obj _⦋0⦌) : B.obj _⦋0⦌ :=
  (eqToHom (congrArg (fun K : KanCat.{u} => K.obj) h)).app (op ⦋0⦌) x

private abbrev moveValue {A B : KanCat.{u}} (h : A = B) : A.obj ⟶ B.obj :=
  eqToHom (congrArg (fun K : KanCat.{u} => K.obj) h)

private theorem evaluate_triangleInterval
    (T : spaces.{u} _⦋2⦌) {A D : KanCat.{u}}
    (hA : T.obj (node 0) = A) (hD : T.obj (node 2) = D)
    {w : (KanHom A D) _⦋1⦌} (hw : HEq w (coherentTriangleEdge T))
    {f g : A.obj ⟶ D.obj} (H : SSet.Homotopy f g)
    (hH : H.h = functorSimplicialSetSimplexEquiv A.obj D.obj ⦋1⦌ w)
    (p : A.obj _⦋0⦌) :
    triangleInterval T ≫ evalAtVertex (movePoint hA.symm p) _ ≫ moveValue hD =
      SSet.yonedaEquiv.symm (SliceClassification.homEdge H p).edge := by
  subst A D
  have hw' := eq_of_heq hw
  subst w
  rw [moveValue, eqToHom_refl, Category.comp_id]
  change triangleInterval T ≫ evalAtVertex p _ = _
  rw [SliceClassification.homEdge_yoneda, comp_evalAtVertex, hH]
  have h := congrArg SSet.yonedaEquiv.symm (triangleInterval_yoneda T)
  rw [Equiv.symm_apply_apply] at h
  exact congrArg (fun t => lift (SSet.const p) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry t) h

private theorem triangle_src {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (S : Edge.CompStruct e f g) :
    S.simplex.obj (node 0) = spaces.vertexEquiv x :=
  congrArg spaces.vertexEquiv ((congrArg (spaces.{u}.δ (1 : Fin 2)) S.d₂).trans e.src_eq)

private theorem triangle_tgt {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (S : Edge.CompStruct e f g) :
    S.simplex.obj (node 2) = spaces.vertexEquiv z :=
  congrArg spaces.vertexEquiv ((congrArg (spaces.{u}.δ (0 : Fin 2)) S.d₀).trans f.tgt_eq)

private theorem evaluate_homComp (A B D : KanCat.{u})
    (f : (Δ[1] : SSet.{u}) ⟶ KanHom A B) (g : (Δ[1] : SSet.{u}) ⟶ KanHom B D)
    (p : A.obj _⦋0⦌) :
    lift f g ≫ eComp SSet.{u} A B D ≫ evalAtVertex p D.obj =
      lift (f ≫ evalAtVertex p B.obj) g ≫ (ihom.ev B.obj).app D.obj := by
  rw [comp_evalAtVertex]
  change lift f g ≫ lift (SSet.const p) (𝟙 _) ≫ uncurry (MonoidalClosed.comp A.obj B.obj D.obj) = _
  rw [MonoidalClosed.comp_eq, uncurry_curry]
  ext n v
  rfl

private theorem evaluate_homComp_of_const (A B D : KanCat.{u})
    (f : (Δ[1] : SSet.{u}) ⟶ KanHom A B) (g : (Δ[1] : SSet.{u}) ⟶ KanHom B D)
    (p : A.obj _⦋0⦌) (q : B.obj _⦋0⦌)
    (hf : f ≫ evalAtVertex p B.obj = SSet.const q) :
    lift f g ≫ eComp SSet.{u} A B D ≫ evalAtVertex p D.obj = g ≫ evalAtVertex q D.obj := by
  rw [evaluate_homComp, hf, comp_evalAtVertex, uncurry_eq]
  ext n v
  rfl

private theorem const_yoneda_one {Y : SSet.{u}} (z : Y _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const (X := Δ[1]) z) = Y.σ 0 z := by
  change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z = _
  exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ => Y.map α.op z) (by decide)

private theorem edgePath_eq_const {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    edgePath.{u} i j h = SSet.const (nerveEquiv.symm (thickeningEndpointPath (ULift.up.{u} i) (ULift.up j) h)) := by
  apply SSet.yonedaEquiv.injective
  rw [edgePath, Equiv.apply_symm_apply, const_yoneda_one]
  exact ComposableArrows.ext₁ rfl rfl (InducedCategory.hom_ext (Subsingleton.elim _ _))

private theorem shortInterval_eval (T : spaces.{u} _⦋2⦌)
    (p : (T.obj (node 0)).obj _⦋0⦌) :
    shortInterval T 0 1 (by decide) ≫ evalAtVertex p (T.obj (node 1)).obj =
      SSet.const ((simplicialNerveEdgeHom (spaces.{u}.δ 2 T)).hom.app (op ⦋0⦌) p) := by
  rw [shortInterval, edgePath_eq_const, SSet.const_comp, SSet.const_comp]
  apply congrArg SSet.const
  rw [← ev_app (simplicialNerveEdgeHom (spaces.{u}.δ 2 T)) p]
  let A := (T.obj (node 0)).obj
  let B := (T.obj (node 1)).obj
  let z : ((ihom A).obj B) _⦋0⦌ := (T.map (node 0) (node 1)).app (op ⦋0⦌)
    (nerveEquiv.symm (thickeningEndpointPath (ULift.up.{u} (0 : Fin 3)) (ULift.up 1) (by decide)))
  change ((ihom.ev A).app B).app (op ⦋0⦌)
      ((SSet.const p).app (op ⦋0⦌) z, z) = _
  have hp : (SSet.const p).app (op ⦋0⦌) z = p := by
    change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p = p
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id]
    exact ConcreteCategory.congr_hom (A.map_id _) p
  rw [hp]
  apply congrArg (fun v => ((ihom.ev (T.obj (node 0)).obj).app
    (T.obj (node 1)).obj).app (op ⦋0⦌) (p, v))
  rw [simplicialNerveEdgeHom, eHomEquiv_thickeningFunctorHom]
  change (T.map (node 0) (node 1)).app (op ⦋0⦌) _ =
    (T.map (node 0) (node 1)).app (op ⦋0⦌) _
  apply congrArg ((T.map (node 0) (node 1)).app (op ⦋0⦌))
  apply ComposableArrows.ext₀
  apply SimplicialThickening.Path.ext
  let α := (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap
  change {ULift.up 0, ULift.up 1} = α '' ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 2)))
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

private theorem readStageEdge {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (S : spaces.{u} _⦋1⦌) (h : S = e.edge)
    (h₀ : S.obj (node 0) = spaces.vertexEquiv x)
    (h₁ : S.obj (node 1) = spaces.vertexEquiv y)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    (simplicialNerveEdgeHom S).hom.app (op ⦋0⦌) (movePoint h₀.symm p) =
      movePoint h₁.symm ((spacesHom e).hom.app (op ⦋0⦌) p) := by
  obtain ⟨e, hx, hy⟩ := e
  change S = e at h
  subst S x y
  simp [spacesHom, movePoint]
  rfl

private theorem squareClass_of_constantSide {Y : SSet.{u}} [Y.KanComplex]
    {a b c : Y _⦋0⦌} (f : Edge a b) (g : Edge b c) (h : Edge a c)
    (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hf : squareSide 1 0 ≫ S = SSet.yonedaEquiv.symm f.edge)
    (hg : squareSide 0 1 ≫ S = SSet.yonedaEquiv.symm g.edge)
    (hh : squareSide 0 0 ≫ S = SSet.yonedaEquiv.symm h.edge)
    (hk : ∃ z, squareSide 1 1 ≫ S = SSet.const z) :
    homMk f ≫ homMk g = homMk h := by
  obtain ⟨z, hz⟩ := hk
  have hc : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ squareSide 1 1 =
      stdSimplex.δ (0 : Fin 2) ≫ squareSide 0 0 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, squareSide_app, squareSide_app,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl]
    have hconst (a x : (Δ[1] : SSet.{u}) _⦋0⦌) :
        (SSet.const (X := Δ[1]) a).app (op ⦋0⦌) x = a := by
      change (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id]
      exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id _) a
    rw [hconst, hconst, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have hz' : z = c := by
    have H := congrArg (fun q => SSet.yonedaEquiv (q ≫ S)) hc
    simp only [Category.assoc, hz, hh, SSet.comp_const, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at H
    exact H.trans h.tgt_eq
  subst z
  have hId : squareSide 1 1 ≫ S = SSet.yonedaEquiv.symm (Edge.id c).edge := by
    rw [hz]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, const_yoneda_one]
    rfl
  have H := square_commutes f g h (Edge.id c) S hf hg hh hId
  have H' := congrArg (fromFundamentalGroupoid Y).map H
  simpa only [Functor.map_comp, fromFundamentalGroupoid_obj_mk,
    fromFundamentalGroupoid_map_homMk, HomotopyCategory.homMk_id,
    Category.comp_id] using H'

private theorem apexSquare_side_constant (T : spaces.{u} _⦋3⦌)
    (hc : ∃ z, (spaces.{u}.δ 3 T).map (node 0) (node 2) = SSet.const z) :
    ∃ z, squareSide 1 1 ≫ apexSquare T = SSet.const z := by
  obtain ⟨w, hw⟩ := hc
  rw [(apexSquare_side_whiskered T).2, triangleInterval, shortInterval, hw, edgePath_eq_const]
  have hp {A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
      lift (SSet.const (X := Δ[1]) a) (SSet.const b) =
        (SSet.const (X := Δ[1]) (Y := A ⊗ B) (a, b)) := rfl
  simp only [SSet.comp_const, SSet.const_comp, hp]
  exact ⟨_, rfl⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

private theorem evaluate_originalSourceConeTriangle (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) :
    let T := originalSourceConeTriangle K r
    triangleInterval T.simplex ≫ evalAtVertex (movePoint (triangle_src T).symm
      (originalComparisonStagePoint K b v)) _ ≫ moveValue (triangle_tgt T) =
      SSet.yonedaEquiv.symm (originalSourceRefinementPath K r v).edge := by
  let T := originalSourceConeTriangle K r
  let w := triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁
  exact evaluate_triangleInterval T.simplex (triangle_src T) (triangle_tgt T)
    w.property.2.2 (sourceRefinementHomotopy K r) rfl (originalComparisonStagePoint K b v)

private theorem evaluate_originalSourceConeTriangle_at (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) (T : spaces.{u + 1} _⦋2⦌)
    (hT : T = (originalSourceConeTriangle K r).simplex)
    (hA : T.obj (node 0) = spaces.vertexEquiv
      ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage b)))
    (hD : T.obj (node 2) = spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) :
    triangleInterval T ≫ evalAtVertex (movePoint hA.symm (originalComparisonStagePoint K b v)) _ ≫ moveValue hD =
      SSet.yonedaEquiv.symm (originalSourceRefinementPath K r v).edge := by
  subst T
  exact evaluate_originalSourceConeTriangle K r v

private theorem precomp_assoc_at (r : a ⟶ b) (s : b ⟶ c)
    (v : c.obj.left ⟶ constantCoefficient K.obj) :
    (r ≫ s).hom.left ≫ v = r.hom.left ≫ s.hom.left ≫ v :=
  Category.assoc _ _ _

/-- The forward paths of the literal source cone compose at the actual Kan
apex. The only endpoint transport is associativity of strict precomposition. -/
theorem originalSourceRefinementPath_comp (r : a ⟶ b) (s : b ⟶ c)
    (v : c.obj.left ⟶ constantCoefficient K.obj) :
    homMk (originalSourceRefinementPath K s v) ≫
      homMk (originalSourceRefinementPath K r (s.hom.left ≫ v)) =
    homMk ((originalSourceRefinementPath K (r ≫ s) v).ofEq rfl
      (congrArg (sourceApexPoint K a) (precomp_assoc_at K r s v))) := by
  let Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  let : Y.KanComplex := (spaces.vertexEquiv _).property
  let T := SSet.yonedaEquiv (originalSourceConeTetrahedron K r s)
  obtain ⟨H₀, H₁, H₂⟩ := originalSourceConeTetrahedron_faces K r s
  have hC : T.obj (node 0) = spaces.vertexEquiv
      ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage c)) :=
    (congrArg (fun A => A.obj (node 0)) H₂).trans (triangle_src (originalSourceConeTriangle K s))
  have hB : T.obj (node 1) = spaces.vertexEquiv
      ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage b)) :=
    (congrArg (fun A => A.obj (node 0)) H₀).trans (triangle_src (originalSourceConeTriangle K r))
  have hY : T.obj (node 3) = spaces.vertexEquiv (originalComparisonSource K) :=
    (congrArg (fun A => A.obj (node 2)) H₂).trans (triangle_tgt (originalSourceConeTriangle K s))
  let p := movePoint hC.symm (originalComparisonStagePoint K c v)
  let q := movePoint hB.symm (originalComparisonStagePoint K b (s.hom.left ≫ v))
  let S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y :=
    apexSquare T ≫ evalAtVertex p _ ≫ moveValue hY
  apply squareClass_of_constantSide (S := S)
  · dsimp only [S]
    rw [← Category.assoc, (apexSquare_side_direct T).1]
    exact evaluate_originalSourceConeTriangle_at K s v _ H₂ hC hY
  · have hE : spaces.{u + 1}.δ 2 (spaces.{u + 1}.δ 3 T) = (sourceStageRefinement K s).edge := by
      have he := SSet.δ_comp_δ_apply (by decide : (2 : Fin 3) ≤ (2 : Fin 3)) T
      exact he.trans ((congrArg (spaces.{u + 1}.δ (2 : Fin 3)) H₂).trans
        (originalSourceConeTriangle K s).d₂)
    have hq : shortInterval (spaces.{u + 1}.δ 3 T) 0 1 (by decide) ≫
        evalAtVertex p (T.obj (node 1)).obj = SSet.const q := by
      refine (shortInterval_eval (spaces.{u + 1}.δ 3 T) p).trans (congrArg SSet.const ?_)
      exact (readStageEdge (sourceStageRefinement K s) _ hE hC hB
        (originalComparisonStagePoint K c v)).trans
        (congrArg (movePoint hB.symm) (originalStageRefinement_point K s v))
    let A := T.obj (node 0)
    let B := T.obj (node 1)
    let D := T.obj (node 3)
    let f : (Δ[1] : SSet.{u + 1}) ⟶ KanHom A B :=
      shortInterval (spaces.{u + 1}.δ 3 T) 0 1 (by decide)
    let g : (Δ[1] : SSet.{u + 1}) ⟶ KanHom B D := triangleInterval (spaces.{u + 1}.δ 0 T)
    let h := lift f g ≫ eComp SSet.{u + 1} A B D
    have hEval : h ≫ evalAtVertex p D.obj = g ≫ evalAtVertex q D.obj :=
      evaluate_homComp_of_const A B D f g p q hq
    calc
      squareSide 0 1 ≫ S =
          (squareSide 0 1 ≫ apexSquare T) ≫ evalAtVertex p D.obj ≫ moveValue hY :=
        (Category.assoc _ _ _).symm
      _ = h ≫ evalAtVertex p D.obj ≫ moveValue hY :=
        congrArg (fun m => m ≫ evalAtVertex p D.obj ≫ moveValue hY) (apexSquare_side_whiskered T).1
      _ = g ≫ evalAtVertex q D.obj ≫ moveValue hY :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ moveValue hY) hEval)).trans (Category.assoc _ _ _)
      _ = _ := evaluate_originalSourceConeTriangle_at K r (s.hom.left ≫ v) _ H₀ hB hY
  · dsimp only [S]
    rw [← Category.assoc, (apexSquare_side_direct T).2]
    exact evaluate_originalSourceConeTriangle_at K (r ≫ s) v _ H₁ hC hY
  · obtain ⟨w, hw⟩ := apexSquare_side_constant T (originalSourceTetrahedron_base_map K r s)
    change ∃ z, squareSide 1 1 ≫ (apexSquare T ≫ evalAtVertex p _ ≫ moveValue hY) = SSet.const z
    rw [← Category.assoc, hw, SSet.const_comp]
    exact ⟨_, rfl⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
