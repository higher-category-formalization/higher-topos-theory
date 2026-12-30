module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlus
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlus
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.AdjointCompactObjects

/-!
# Step (b) of the printed proof of HTT Proposition 6.2.2.7: the sheaf criterion

Step (b) of the printed proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed p. 583) shows that `T_κ F` is a sheaf, using the diagonal maps `φ` of
HTT Remark 6.2.2.15.

The printed argument passes to the filtered colimit of the restriction maps
`θ_α : Map(j C, T_α F) ⟶ Map(U, T_α F)`. Two independent homotopy-commutative triangles
`φ ∘ θ_α ≃ (u)_*` and `θ_{α+1} ∘ φ ≃ (u)_*` at each stage do not make the colimit map an
equivalence: the homotopies must be coherent. This file avoids the colimit and argues at the last
stage instead. It isolates two inputs as explicit propositions:

- `PlusDiagonal J`: HTT Remark 6.2.2.15 in mapping-space form: for a presheaf `G` and a covering
  monomorphism `i : U ⟶ j(C)` there is a map `φ : Map(U, G) ⟶ Map(j C, G†)` with
  `φ ∘ i^* ≃ (u_G)_*` and `i^* ∘ φ ≃ (u_G)_*`;
- `PlusStable J κ`: the plus unit at the last stage `T_κ` of a transfinite plus construction is an
  equivalence.

If `u_G` is an equivalence, then `φ` has a left and a right homotopy inverse, so `i^*` is an
equivalence and `G` is a sheaf (`isSiteSheaf_of_plusDiagonal`). Hence `PlusStable J κ` and
`PlusDiagonal J` give step (b), `PlusIterationIsSheaf J κ` (`plusIterationIsSheaf_of_plusStable`).

## Mapping spaces

All mapping spaces are values of the two-variable map `printedYonedaMap X.op` of the printed
Yoneda embedding. `mappingPair a b` evaluates it on a covariant family `a` and a contravariant
family `b`; `representedEdge z f` (`Map(f, z)`), `corepresentedEdge x g` (`Map(x, g)`),
`compactTestCone x c` (`Map(x, c(-))`) and the precomposition transformation
`precompositionTransformation f c` (`Map(f, c(-))`) are all of this form.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Mapping spaces as values of the two-variable Yoneda map -/

section MappingSpaces

variable {X : SSet.{v}}

/-- The mapping space functor `Map_X(-, -)` evaluated on a covariant family `a` (in the second
variable) and a contravariant family `b` (in the first variable). -/
@[expose] def mappingPair {T : SSet.{v + 1}} (a : T ⟶ (SSet.uliftFunctor.{v + 1, v}).obj X.op.op)
    (b : T ⟶ (SSet.uliftFunctor.{v + 1, v}).obj X.op) : T ⟶ spaces.{v} :=
  lift a b ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} X.op.op X.op ≫
    printedYonedaMap X.op

theorem comp_mappingPair {S T : SSet.{v + 1}} (h : S ⟶ T)
    (a : T ⟶ (SSet.uliftFunctor.{v + 1, v}).obj X.op.op)
    (b : T ⟶ (SSet.uliftFunctor.{v + 1, v}).obj X.op) :
    h ≫ mappingPair a b = mappingPair (h ≫ a) (h ≫ b) := by
  rw [mappingPair, mappingPair, comp_lift_assoc]

private theorem uliftFunctor_map_lift {T A B : SSet.{v}} (a : T ⟶ A) (b : T ⟶ B) :
    (SSet.uliftFunctor.{v + 1, v}).map (lift a b) =
      lift ((SSet.uliftFunctor.{v + 1, v}).map a) ((SSet.uliftFunctor.{v + 1, v}).map b) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A B := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply Prod.ext
  · exact (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} A B) d)
        ⟨ULift.up (a.app d s.down), ULift.up (b.app d s.down)⟩)).symm
  · exact (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} A B) d)
        ⟨ULift.up (a.app d s.down), ULift.up (b.app d s.down)⟩)).symm

/-- The represented edge `Map(f, z)` is a value of `mappingPair`. -/
theorem representedEdge_eq_mappingPair (z : X _⦋0⦌) (f : (Δ[1] : SSet.{v}) ⟶ X) :
    LocalEquivalences.representedEdge z f =
      mappingPair (SSet.const (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)))
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (edgeOp f)) := by
  rw [LocalEquivalences.representedEdge, LocalEquivalences.representedBy, comp_evalAtVertex,
    printedYonedaEmbedding, uncurry_curry, mappingPair]
  simp only [← Category.assoc]
  congr 2

/-- The corepresented functor `Map(x, -)` is a value of `mappingPair`. -/
theorem printedCovariantYonedaRestriction_eq_mappingPair (x : X _⦋0⦌) :
    printedCovariantYonedaRestriction x =
      mappingPair ((SSet.uliftFunctor.{v + 1, v}).map (SSet.opFunctorCompOpFunctorIso.app X).inv)
        ((SSet.uliftFunctor.{v + 1, v}).map (SSet.const (SSet.opObjEquiv.symm x : X.op _⦋0⦌))) := by
  rw [printedCovariantYonedaRestriction, uliftFunctor_map_lift, mappingPair, Category.assoc]
  rfl

/-- The corepresented edge `Map(x, g) : Map(x, g(0)) ⟶ Map(x, g(1))`. -/
@[expose] def corepresentedEdge (x : X _⦋0⦌) (g : (Δ[1] : SSet.{v}) ⟶ X) :
    (Δ[1] : SSet.{v + 1}) ⟶ spaces.{v} :=
  (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map g ≫
    printedCovariantYonedaRestriction x

private theorem δ_comp_uliftStdIso_inv (i : Fin 2) :
    stdSimplex.δ i ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv =
      (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.δ i) := by
  rfl

private theorem δ_comp_eq_const {Y : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ Y) (i : Fin 2) :
    stdSimplex.δ i ≫ g = SSet.const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 - i))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem edgeOp_app_vertex (f : (Δ[1] : SSet.{v}) ⟶ X) (i : Fin 2) :
    (edgeOp f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 - i)) =
      SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  fin_cases i <;> rfl

private theorem δ_comp_edgeOp (f : (Δ[1] : SSet.{v}) ⟶ X) (i : Fin 2) :
    stdSimplex.δ i ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (edgeOp f) =
      (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map
        (SSet.const (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) := by
  rw [reassoc_of% δ_comp_uliftStdIso_inv, ← Functor.map_comp, δ_comp_eq_const, edgeOp_app_vertex]

private theorem functionSpaceVertexEquiv_symm_curry' {A T D : SSet.{v + 1}} (φ : A ⊗ T ⟶ D)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv A D).symm ((curry φ).app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ φ := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (𝟙 A) (SSet.const t) ≫ φ) ≫ 𝟙 _))
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem functorOfPoint_δ_curry {A T D : SSet.{v + 1}} (φ : A ⊗ T ⟶ D)
    (p : (Δ[0] : SSet.{v + 1}) ⟶ T) :
    functorOfPoint (p ≫ curry φ) = lift (𝟙 A) (SSet.const (SSet.yonedaEquiv p)) ≫ φ := by
  rw [functorOfPoint, SSet.yonedaEquiv_comp]
  exact functionSpaceVertexEquiv_symm_curry' φ _

variable {K : SSet.{v}}

/-- The lifted right cone `(L K)^▷ ≅ L (K^▷)`. -/
@[expose] def coneULiftIso (K : SSet.{v}) :
    simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K) ≅
      (SSet.uliftFunctor.{v + 1, v}).obj (simplicialRightCone K) :=
  (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).symm

private theorem compactTestCone_eq_mappingPair (x : X _⦋0⦌) (c : simplicialRightCone K ⟶ X) :
    compactTestCone x c =
      mappingPair ((coneULiftIso K).hom ≫
          (SSet.uliftFunctor.{v + 1, v}).map (c ≫ (SSet.opFunctorCompOpFunctorIso.app X).inv))
        ((coneULiftIso K).hom ≫ (SSet.uliftFunctor.{v + 1, v}).map
          (c ≫ SSet.const (SSet.opObjEquiv.symm x : X.op _⦋0⦌))) := by
  have h : compactTestCone x c = (coneULiftIso K).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map c ≫ printedCovariantYonedaRestriction x := rfl
  rw [h, printedCovariantYonedaRestriction_eq_mappingPair, comp_mappingPair, comp_mappingPair,
    Functor.map_comp, Functor.map_comp]

/-- The precomposition transformation `Map(f, c(-)) : Map(f(1), c(-)) ⟶ Map(f(0), c(-))` along a
cone `c`, as an edge of `Fun(K^▷, 𝒮)`. -/
@[expose] def precompositionTransformation (f : (Δ[1] : SSet.{v}) ⟶ X)
    (c : simplicialRightCone K ⟶ X) :
    (Δ[1] : SSet.{v + 1}) ⟶
      (ihom (simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K))).obj spaces.{v} :=
  curry (mappingPair (fst _ _ ≫ (coneULiftIso K).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map (c ≫ (SSet.opFunctorCompOpFunctorIso.app X).inv))
    (snd _ _ ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (edgeOp f)))

private theorem functorOfPoint_δ_precompositionTransformation (f : (Δ[1] : SSet.{v}) ⟶ X)
    (c : simplicialRightCone K ⟶ X) (i : Fin 2) :
    functorOfPoint (stdSimplex.δ i ≫ precompositionTransformation f c) =
      compactTestCone (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) c := by
  rw [precompositionTransformation, functorOfPoint_δ_curry, comp_mappingPair,
    compactTestCone_eq_mappingPair]
  congr 1
  · rw [lift_snd_assoc]
    have hc : SSet.const (X := simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K))
        (SSet.yonedaEquiv (stdSimplex.δ i)) =
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ i := by
      conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ i),
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    have hc' : c ≫ SSet.const (SSet.opObjEquiv.symm
          (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) : X.op _⦋0⦌) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (SSet.opObjEquiv.symm
          (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      rw [SSet.comp_const, SSet.comp_const]
    rw [hc, Category.assoc, δ_comp_edgeOp, hc', Functor.map_comp]
    simp only [← Category.assoc]
    congr 1

/-- The source of the precomposition transformation is `Map(f(1), c(-))`. -/
theorem functorOfPoint_source_precompositionTransformation (f : (Δ[1] : SSet.{v}) ⟶ X)
    (c : simplicialRightCone K ⟶ X) :
    functorOfPoint (stdSimplex.δ (1 : Fin 2) ≫ precompositionTransformation f c) =
      compactTestCone (edgeTarget f) c :=
  functorOfPoint_δ_precompositionTransformation f c 1

/-- The target of the precomposition transformation is `Map(f(0), c(-))`. -/
theorem functorOfPoint_target_precompositionTransformation (f : (Δ[1] : SSet.{v}) ⟶ X)
    (c : simplicialRightCone K ⟶ X) :
    functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ precompositionTransformation f c) =
      compactTestCone (edgeSource f) c :=
  functorOfPoint_δ_precompositionTransformation f c 0

/-- The component of the precomposition transformation at a vertex `w` of the cone is the
represented edge `Map(f, c(w))`. -/
theorem precompositionTransformation_evalAtVertex (f : (Δ[1] : SSet.{v}) ⟶ X)
    (c : simplicialRightCone K ⟶ X)
    (w : (simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K)) _⦋0⦌) :
    precompositionTransformation f c ≫ evalAtVertex w spaces.{v} =
      LocalEquivalences.representedEdge
        (c.app (op ⦋0⦌) ((coneULiftIso K).hom.app (op ⦋0⦌) w).down) f := by
  rw [precompositionTransformation, comp_evalAtVertex, uncurry_curry, comp_mappingPair,
    representedEdge_eq_mappingPair]
  congr 1
  rw [lift_fst_assoc, SSet.const_comp]
  rfl

/-- Along an edge `e` of `K`, the corepresented cone `Map(x, c(-))` is the corepresented edge
`Map(x, c(e))`. -/
theorem coneEdge_comp_compactTestCone (x : X _⦋0⦌) (c : simplicialRightCone K ⟶ X)
    (e : (Δ[1] : SSet.{v}) ⟶ K) :
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e ≫
        simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K) ≫
          compactTestCone x c =
      corepresentedEdge x (e ≫ simplicialRightConeDiagram.app K ≫ c) := by
  have h : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K) ≫
      (coneULiftIso K).hom =
        (SSet.uliftFunctor.{v + 1, v}).map (simplicialRightConeDiagram.app K) :=
    (Iso.comp_inv_eq _).2 (uliftJoinStdIso_inl.{v, v + 1} K ⦋0⦌).symm
  have h' : compactTestCone x c = (coneULiftIso K).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map c ≫ printedCovariantYonedaRestriction x := rfl
  rw [h', reassoc_of% h, corepresentedEdge, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

/-- The vertex of `(L K)^▷` given by a vertex of `K`. -/
abbrev liftedConeVertex {K : SSet.{v}} (x : K _⦋0⦌) :
    (simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K)) _⦋0⦌ :=
  (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K)).app (op ⦋0⦌)
    (ULift.up x)

/-- The edge of `(L K)^▷` given by an edge of `K`. -/
abbrev liftedConeEdge {K : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ K) :
    (Δ[1] : SSet.{v + 1}) ⟶ simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K) :=
  (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e ≫
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K)

/-- The cone point of `(L K)^▷`. -/
abbrev liftedConeApex (K : SSet.{v}) :
    (simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K)) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app ((SSet.uliftFunctor.{v + 1, v}).obj K))

theorem coneULiftIso_hom_liftedConeVertex {K : SSet.{v}} (x : K _⦋0⦌) :
    (coneULiftIso K).hom.app (op ⦋0⦌) (liftedConeVertex x) =
      ULift.up ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) x) := by
  have h : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v + 1, v}).obj K) ≫
      (coneULiftIso K).hom =
        (SSet.uliftFunctor.{v + 1, v}).map (simplicialRightConeDiagram.app K) :=
    (Iso.comp_inv_eq _).2 (uliftJoinStdIso_inl.{v, v + 1} K ⦋0⦌).symm
  exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) (ULift.up x)) h

theorem coneULiftIso_hom_liftedConeApex (K : SSet.{v}) :
    (coneULiftIso K).hom.app (op ⦋0⦌) (liftedConeApex K) =
      ULift.up (SSet.yonedaEquiv (simplicialRightConePoint.app K)) := by
  have h₀ : (SSet.uliftFunctor.{v + 1, v}).map (simplicialJoinInr K (Δ[0] : SSet.{v})) ≫
      (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).hom =
        (uliftStdIso.{v, v + 1} ⦋0⦌).hom ≫
          simplicialJoinInr ((SSet.uliftFunctor.{v + 1, v}).obj K) (Δ[0] : SSet.{v + 1}) := by
    exact (congrArg (· ≫ _) (uliftJoinIso_inr.{v, v + 1} K (Δ[0] : SSet.{v}))).trans
      (simplicialJoinInr_naturality (𝟙 _) (uliftStdIso ⦋0⦌).hom)
  have h : simplicialRightConePoint.app ((SSet.uliftFunctor.{v + 1, v}).obj K) ≫
      (coneULiftIso K).hom =
        (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{v + 1, v}).map (simplicialRightConePoint.app K) := by
    exact (Iso.comp_inv_eq _).2
      ((congrArg ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ ·) h₀).trans (Iso.inv_hom_id_assoc _ _)).symm
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h'
  exact h'

end MappingSpaces

/-! ### Section 2: Equivalences from two triangles -/

section Triangles

/-- An edge of a simplicial set with an inverse (two composition triangles with identities) is
an isomorphism in the homotopy category. -/
private theorem isIso_homMk_of_invStruct {Y : SSet.{v}} {x y : Y _⦋0⦌} {e : Edge x y}
    (I : e.InvStruct) : IsIso (HomotopyCategory.homMk e) :=
  ⟨⟨HomotopyCategory.homMk I.inv,
    by rw [HomotopyCategory.homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id],
    by rw [HomotopyCategory.homMk_comp_homMk I.invHomId, HomotopyCategory.homMk_id]⟩⟩

/-- Simplicial maps preserve equivalence edges out of a quasicategory. -/
theorem isEquivalenceEdge_comp {Y Z : SSet.{v}} [Y.Quasicategory]
    {e : (Δ[1] : SSet.{v}) ⟶ Y} (he : IsEquivalenceEdge e) (F : Y ⟶ Z) :
    IsEquivalenceEdge (e ≫ F) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  exact isIso_homMk_of_invStruct ((I.map F).ofEq (by
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]))

private def upLiftedEdge {Y : SSet.{v}} {x y : Y _⦋0⦌} (e : Edge x y) :
    ((SSet.uliftFunctor.{v + 1, v}).obj Y).Edge (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

private def upLiftedComp {Y : SSet.{v}} {x y z : Y _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (σ : Edge.CompStruct f g h) :
    Edge.CompStruct (upLiftedEdge f) (upLiftedEdge g) (upLiftedEdge h) :=
  Edge.CompStruct.mk (ULift.up σ.simplex) (congrArg ULift.up σ.d₂)
    (congrArg ULift.up σ.d₀) (congrArg ULift.up σ.d₁)

private def upLiftedInvStruct {Y : SSet.{v}} {x y : Y _⦋0⦌} {e : Edge x y}
    (I : e.InvStruct) : (upLiftedEdge e).InvStruct where
  inv := upLiftedEdge I.inv
  homInvId := (upLiftedComp I.homInvId).ofEq rfl rfl rfl
  invHomId := (upLiftedComp I.invHomId).ofEq rfl rfl rfl

/-- The universe lift of an equivalence edge is an equivalence edge. -/
theorem isEquivalenceEdge_uliftEdge {Y : SSet.{v}} [Y.Quasicategory]
    {g : (Δ[1] : SSet.{v}) ⟶ Y} (hg : IsEquivalenceEdge g) :
    IsEquivalenceEdge ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map g) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hg
  exact isIso_homMk_of_invStruct ((upLiftedInvStruct I).ofEq rfl)

/-- `Map(x, -)` carries equivalences to equivalences of spaces. -/
theorem isEquivalenceEdge_corepresentedEdge {X : SSet.{v}} [X.Quasicategory] (x : X _⦋0⦌)
    {g : (Δ[1] : SSet.{v}) ⟶ X} (hg : IsEquivalenceEdge g) :
    IsEquivalenceEdge (corepresentedEdge x g) := by
  let : ((SSet.uliftFunctor.{v + 1, v}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  rw [corepresentedEdge, ← Category.assoc]
  exact isEquivalenceEdge_comp (isEquivalenceEdge_uliftEdge hg) _

/-- **Two triangles.** Let `σ₁` and `σ₂` be 2-simplices of a quasicategory with
`d₀ σ₁ = d₂ σ₂ = φ`. If the long edges `d₁ σ₁ ≃ φ ∘ d₂ σ₁` and `d₁ σ₂ ≃ d₀ σ₂ ∘ φ` are
equivalences, then `φ` has a left and a right inverse, so `d₂ σ₁` is an equivalence. -/
theorem isEquivalenceEdge_of_two_triangles {Y : SSet.{v}} [Y.Quasicategory]
    (σ₁ σ₂ : (Δ[2] : SSet.{v}) ⟶ Y)
    (hφ : stdSimplex.δ 0 ≫ σ₁ = stdSimplex.δ 2 ≫ σ₂)
    (ha : IsEquivalenceEdge (stdSimplex.δ 1 ≫ σ₁))
    (hb : IsEquivalenceEdge (stdSimplex.δ 1 ≫ σ₂)) :
    IsEquivalenceEdge (stdSimplex.δ 2 ≫ σ₁) := by
  obtain ⟨x₀, x₁, x₂, θ, φ, a, c₁, hc₁⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ₁)
  obtain ⟨y₀, y₁, y₂, φ', θ', b, c₂, hc₂⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ₂)
  have face₁ (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ σ₁) = Y.δ i c₁.simplex := by
    rw [hc₁, stdSimplex.yonedaEquiv_δ_comp]
  have face₂ (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ σ₂) = Y.δ i c₂.simplex := by
    rw [hc₂, stdSimplex.yonedaEquiv_δ_comp]
  have hφφ : φ'.edge = φ.edge := by
    rw [← c₂.d₂, ← face₂, ← hφ, face₁, c₁.d₀]
  obtain rfl : y₀ = x₁ := by rw [← φ'.src_eq, hφφ, φ.src_eq]
  obtain rfl : y₁ = x₂ := by rw [← φ'.tgt_eq, hφφ, φ.tgt_eq]
  obtain rfl : φ' = φ := Edge.ext hφφ
  have ha' : IsIso (HomotopyCategory.homMk a) :=
    isIso_homMk_of_edge_eq _ a (by rw [Edge.mk'_edge, face₁, c₁.d₁]) ha
  have hb' : IsIso (HomotopyCategory.homMk b) :=
    isIso_homMk_of_edge_eq _ b (by rw [Edge.mk'_edge, face₂, c₂.d₁]) hb
  have e₁ := HomotopyCategory.homMk_comp_homMk c₁
  have e₂ := HomotopyCategory.homMk_comp_homMk c₂
  have hr : HomotopyCategory.homMk φ' ≫ (HomotopyCategory.homMk θ' ≫ inv (HomotopyCategory.homMk b)) =
      𝟙 _ := by rw [← Category.assoc, e₂, IsIso.hom_inv_id]
  have hl : (inv (HomotopyCategory.homMk a) ≫ HomotopyCategory.homMk θ) ≫ HomotopyCategory.homMk φ' =
      𝟙 _ := by rw [Category.assoc, e₁, IsIso.inv_hom_id]
  have hφi : IsIso (HomotopyCategory.homMk φ') := by
    refine ⟨⟨HomotopyCategory.homMk θ' ≫ inv (HomotopyCategory.homMk b), hr, ?_⟩⟩
    have hlr : inv (HomotopyCategory.homMk a) ≫ HomotopyCategory.homMk θ =
        HomotopyCategory.homMk θ' ≫ inv (HomotopyCategory.homMk b) := by
      calc _ = (inv (HomotopyCategory.homMk a) ≫ HomotopyCategory.homMk θ) ≫
            (HomotopyCategory.homMk φ' ≫
              (HomotopyCategory.homMk θ' ≫ inv (HomotopyCategory.homMk b))) := by
              rw [hr, Category.comp_id]
        _ = _ := by rw [← Category.assoc _ (HomotopyCategory.homMk φ'), hl, Category.id_comp]
    rw [← hlr, hl]
  have hθ : HomotopyCategory.homMk θ = HomotopyCategory.homMk a ≫ inv (HomotopyCategory.homMk φ') := by
    rw [← e₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : IsIso (HomotopyCategory.homMk θ) := by rw [hθ]; infer_instance
  exact isIso_homMk_of_edge_eq θ _ (by rw [Edge.mk'_edge, face₁, c₁.d₂]) this

end Triangles

/-! ### Section 3: HTT Remark 6.2.2.15 and the sheaf criterion -/

section Inputs

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- **HTT Remark 6.2.2.15, mapping-space form.** For a presheaf `G` with plus unit
`u_G : G ⟶ G†` and a covering monomorphism `i : U ⟶ j(C)`, there is a map
`φ : Map(U, G) ⟶ Map(j(C), G†)` with `φ ∘ i^* ≃ (u_G)_*` and `i^* ∘ φ ≃ (u_G)_*`
(2-simplices of `𝒮`). In the printed remark `φ` is the composite
`Map(U, G) ≃ lim_{D ∈ C⁽⁰⁾/C} G(D) ≃ G₀(C) ⟶ G†(C)`. -/
@[expose] def PlusDiagonal : Prop :=
  ∀ (G : (presheaves C) _⦋0⦌) (i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C), i ∈ coveringMonos J →
    ∃ (φ : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1})
      (σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1}),
      stdSimplex.δ 2 ≫ σ₁ = LocalEquivalences.representedEdge G i ∧
      stdSimplex.δ 0 ≫ σ₁ = φ ∧
      stdSimplex.δ 1 ≫ σ₁ = corepresentedEdge (edgeTarget i)
        (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge) ∧
      stdSimplex.δ 2 ≫ σ₂ = φ ∧
      stdSimplex.δ 0 ≫ σ₂ = LocalEquivalences.representedEdge
        (edgeTarget (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge)) i ∧
      stdSimplex.δ 1 ≫ σ₂ = corepresentedEdge (edgeSource i)
        (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge)

variable {J}

/-- **Sheaf criterion from HTT Remark 6.2.2.15.** If the plus unit `u_G : G ⟶ G†` is an
equivalence, then `G` is a sheaf: for a covering monomorphism `i : U ⟶ j(C)` the diagonal map
`φ` of HTT Remark 6.2.2.15 has a left and a right homotopy inverse, so the restriction map
`i^* : Map(j(C), G) ⟶ Map(U, G)` is an equivalence. -/
theorem isSiteSheaf_of_plusDiagonal (hD : PlusDiagonal J) (G : (presheaves C) _⦋0⦌)
    (hu : IsEquivalenceEdge (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge)) :
    IsSiteSheaf J G := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro i hi
  obtain ⟨φ, σ₁, σ₂, h₁, h₂, h₃, h₄, -, h₆⟩ := hD G i hi
  rw [← h₁]
  refine isEquivalenceEdge_of_two_triangles σ₁ σ₂ (h₂.trans h₄.symm) ?_ ?_
  · rw [h₃]; exact isEquivalenceEdge_corepresentedEdge _ hu
  · rw [h₆]; exact isEquivalenceEdge_corepresentedEdge _ hu

/-- **HTT Remark 6.2.2.15, reduced to its filler.** Given, for each covering monomorphism
`i : U ⟶ j(C)`, a map `x : j(C) ⟶ U†` with `i† ∘ x ≃ u_{j(C)}` and `x ∘ i ≃ u_U`, the diagonal
maps `φ = x^* ∘ (-)† : Map(U, G) ⟶ Map(j(C), G†)` witness `PlusDiagonal J`. -/
theorem plusDiagonal_of_plusFiller (hF : PlusFiller J) : PlusDiagonal J :=
  fun G i hi ↦ exists_plusDiagonal_of_plusFiller hF G i hi

end Inputs

/-! ### Section 4: Step (b) from HTT Remark 6.2.2.15 -/

section Assembly

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- **Stability of the transfinite plus construction.** For every transfinite iteration
`d : [0, κ] ⟶ P(C)` of the plus construction (successor edges are plus units, limit stages are
colimits), the plus unit `u : T_κ ⟶ (T_κ)†` at the last stage is an equivalence. -/
@[expose] def PlusStable (κ : Cardinal.{u}) : Prop :=
  ∀ d : nerve (Set.Iic κ.ord) ⟶ presheaves C,
    (∀ (β : Ordinal.{u}) (hβ : β < κ.ord),
      nerveIicEdge (α := κ.ord) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ d =
        SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
          (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨β, Set.mem_Iic.2 hβ.le⟩))).edge) →
    (∀ (γ : Ordinal.{u}) (hγ : γ ≤ κ.ord), Order.IsSuccLimit γ →
      IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ d)) →
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
      (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩))).edge)

variable {J}

/-- **Step (b) of the printed proof of HTT Proposition 6.2.2.7, from HTT Remark 6.2.2.15.** If
the plus unit at the last stage `T_κ` is an equivalence, then `T_κ` is a sheaf. -/
theorem plusIterationIsSheaf_of_plusStable {κ : Cardinal.{u}} (hS : PlusStable J κ)
    (hD : PlusDiagonal J) : PlusIterationIsSheaf J κ :=
  fun d hsucc hlim ↦ isSiteSheaf_of_plusDiagonal hD _ (hS d hsucc hlim)

/-- **Left exactness of sheafification (HTT Proposition 6.2.2.7), from stability of the
transfinite plus construction and HTT Remark 6.2.2.15.** -/
theorem isLeftExactSheafification_of_plusStable {κ : Cardinal.{u}} (hS : PlusStable J κ)
    (hD : PlusDiagonal J) : IsLeftExactSheafification J :=
  isLeftExactSheafification_of_plusIterationIsSheaf (plusIterationIsSheaf_of_plusStable hS hD)

/-- **HTT Proposition 6.2.2.17, from stability of the transfinite plus construction and HTT
Remark 6.2.2.15.** Grothendieck topologies on `C` correspond bijectively to topological strongly
saturated classes in `P(C)`. -/
def topologyEquivTopologicalClassesOfPlusStable
    (hS : ∀ J : InfinityGrothendieckTopology C, ∃ κ : Cardinal.{u}, PlusStable J κ)
    (hD : ∀ J : InfinityGrothendieckTopology C, PlusDiagonal J) :
    InfinityGrothendieckTopology C ≃
      {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) //
        IsTopologicalStronglySaturated.{u + 1, u} W} :=
  topologyEquivTopologicalClassesOfPlusIterationIsSheaf fun J ↦
    (hS J).elim fun _ h ↦ ⟨_, plusIterationIsSheaf_of_plusStable h (hD J)⟩

end Assembly

end

end HigherToposTheory
