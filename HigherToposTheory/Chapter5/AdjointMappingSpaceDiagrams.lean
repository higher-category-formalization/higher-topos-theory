module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents

/-!
# Mapping spaces of an adjunction as diagrams of spaces

Let `f : C ⟶ D` be left adjoint to `g : D ⟶ C`. We compare `Map_D(f -, -)` and `Map_C(-, g -)` as
diagrams of spaces. For an ∞-category `A` and maps `a : K ⟶ Aᵒᵖ`, `b : K ⟶ A`, the diagram
`mappingSpaceDiagram a b : K ⟶ spaces` is the composite of `(a, b)` with the two-variable Yoneda
map `printedYonedaMap A` of HTT §5.1.3. The main result is the homotopy
`mappingSpaceDiagram (a ≫ fᵒᵖ) b ≃ mappingSpaceDiagram a (b ≫ g)`
of diagrams, for every `a : K ⟶ Cᵒᵖ` and `b : K ⟶ D` (`areHomotopic_mappingSpaceDiagram`).

The homotopy is the composite of two natural transformations. The first one is the action of `g` on
mapping spaces, which we take from the collage of the functor of simplicial categories given by
`g`. The second one is precomposition with the unit. At each object their composite is a weak
homotopy equivalence by `isIso_unitMappingSpaceMap`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "RS" => realizationSingularCategory
local notation "N" => simplicialNerveFunctor
local notation "O" => NativeCoherentOpposite.O

section Criterion

private def liftedCylinderIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (X ⊗ Δ[1]) ≅ (SSet.uliftFunctor.{u + 1, u}).obj X ⊗ Δ[1] :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨ULift.up z.down.1, ULift.up z.down.2.down⟩
      invFun := fun z ↦ ULift.up ⟨z.1.down, ULift.up z.2.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private def liftedHomotopy {K : SSet.{u}} {X : SSet.{u + 1}}
    (h : (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ Δ[1]) ⟶ X)
    {a b : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ X}
    (h₀ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 0) ≫ h = a)
    (h₁ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 1) ≫ h = b) :
    SSet.Homotopy a b where
  h := (liftedCylinderIso K).inv ≫ h
  h₀ := by
    rw [← Category.assoc, ← h₀]
    rfl
  h₁ := by
    rw [← Category.assoc, ← h₁]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 1, u}).obj K)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _

private theorem curry_evaluation {P X T : SSet.{u}} (h : P ⊗ T ⟶ X) (p : P _⦋0⦌) :
    MonoidalClosed.curry h ≫ PointwiseIsomorphisms.evaluation P X p =
      lift (SSet.const p) (𝟙 _) ≫ h := by
  conv_rhs => rw [← MonoidalClosed.uncurry_curry h, MonoidalClosed.uncurry_eq]
  rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
    CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

private theorem map_evaluation_edge {P X : SSet.{u}} {a b : P ⟶ X} (h : SSet.Homotopy a b)
    (p : P _⦋0⦌) :
    (((functorSimplicialSetEdgeEquiv a b).symm h).map
      (PointwiseIsomorphisms.evaluation P X p)).edge =
      SSet.yonedaEquiv (lift (SSet.const p) (𝟙 _) ≫ h.h) := by
  change (PointwiseIsomorphisms.evaluation P X p).app _
    (SSet.yonedaEquiv (MonoidalClosed.curry h.h)) = _
  rw [← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (curry_evaluation h.h p)

private theorem homMk_comp_transport_of_edge_eq {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge b c) (e₁' : Edge a' b') (e₂' : Edge b' c')
    (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge) :
    ∃ (ha : a = a') (hc : c = c'), homMk e₁ ≫ homMk e₂ =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫
        (homMk e₁' ≫ homMk e₂') ≫ eqToHom (congrArg HomotopyCategory.mk hc.symm) := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg _ h₁).trans e₁'.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ h₁).trans e₁'.tgt_eq)
  obtain rfl : c = c' := e₂.tgt_eq.symm.trans ((congrArg _ h₂).trans e₂'.tgt_eq)
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact ⟨rfl, rfl, by simp⟩

private theorem isIso_homMk_comp_of_edge_eq {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge b c) (e₁' : Edge a' b') (e₂' : Edge b' c')
    (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge)
    (h : IsIso (homMk e₁' ≫ homMk e₂')) : IsIso (homMk e₁ ≫ homMk e₂) := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg _ h₁).trans e₁'.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ h₁).trans e₁'.tgt_eq)
  obtain rfl : c = c' := e₂.tgt_eq.symm.trans ((congrArg _ h₂).trans e₂'.tgt_eq)
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact h

private theorem isIso_liftedHomotopies_comp {K : SSet.{u}} {X : SSet.{u + 1}} [X.Quasicategory]
    {a b c : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ X}
    (h₁ h₂ : (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ Δ[1]) ⟶ X)
    (h₁₀ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 0) ≫ h₁ = a)
    (h₁₁ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 1) ≫ h₁ = b)
    (h₂₀ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 0) ≫ h₂ = b)
    (h₂₁ : (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 1) ≫ h₂ = c)
    (h : ∀ k : K _⦋0⦌, ∃ (x y z : X _⦋0⦌) (e₁ : Edge x y) (e₂ : Edge y z),
      h₁.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) = e₁.edge ∧
      h₂.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) = e₂.edge ∧
      IsIso (homMk e₁ ≫ homMk e₂)) :
    IsIso (homMk ((functorSimplicialSetEdgeEquiv a b).symm (liftedHomotopy h₁ h₁₀ h₁₁)) ≫
      homMk ((functorSimplicialSetEdgeEquiv b c).symm (liftedHomotopy h₂ h₂₀ h₂₁))) := by
  let P := (SSet.uliftFunctor.{u + 1, u}).obj K
  let E₁ := (functorSimplicialSetEdgeEquiv a b).symm (liftedHomotopy h₁ h₁₀ h₁₁)
  let E₂ := (functorSimplicialSetEdgeEquiv b c).symm (liftedHomotopy h₂ h₂₀ h₂₁)
  have : IsIso (homMk E₁ ≫ homMk E₂) := by
    apply (PointwiseIsomorphisms.isIso_iff (P := P) _).2
    intro k
    refine (congrArg (fun m ↦ IsIso m) ((mapHomotopyCategory
      (PointwiseIsomorphisms.evaluation P X k)).map_comp (homMk E₁) (homMk E₂))).mpr ?_
    change IsIso (homMk (E₁.map (PointwiseIsomorphisms.evaluation P X k)) ≫
      homMk (E₂.map (PointwiseIsomorphisms.evaluation P X k)))
    obtain ⟨x, y, z, e₁, e₂, he₁, he₂, he⟩ := h k.down
    refine isIso_homMk_comp_of_edge_eq _ _ e₁ e₂ ?_ ?_ he
    · refine (map_evaluation_edge _ k).trans (Eq.trans ?_ he₁)
      rfl
    · refine (map_evaluation_edge _ k).trans (Eq.trans ?_ he₂)
      rfl
  exact ‹IsIso (homMk E₁ ≫ homMk E₂)›

end Criterion

section Opposite

/-- The opposite of the coherent nerve is the coherent nerve of the opposite category. -/
abbrev coherentNerveOpIso (B : SmallSimplicialCategory.{u}) : ((N).obj B).op ≅ (N).obj (O B) :=
  simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)

variable {B : SmallSimplicialCategory.{u}}

private theorem yonedaEquiv_opEdgeMap_coherentNerveOpIso (e : (Δ[1] : SSet.{u}) ⟶ (N).obj B) :
    SSet.yonedaEquiv (opEdgeMap e ≫ (coherentNerveOpIso B).hom) =
      (NativeCoherentOpposite.revForward ⦋1⦌).comp SSet.{u}
        (enrichedOppositeFunctor (SSet.yonedaEquiv e)) := by
  have h : SSet.yonedaEquiv (opEdgeMap e) = SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_symm_app]
    have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [h, Equiv.apply_symm_apply, op_id]
    simp
  rw [SSet.yonedaEquiv_comp, h]
  rfl

/-- The opposite of an edge of the coherent nerve of `B`, as an edge of the coherent nerve of the
opposite of `B`. -/
def CoherentNerveEdge.op {x y : B} (e : CoherentNerveEdge x y) :
    CoherentNerveEdge (C := O B) (.op y) (.op x) :=
  ⟨opEdgeMap e.val ≫ (coherentNerveOpIso B).hom, by
    refine ⟨(coherentNerveEdge_source _).trans ?_, (coherentNerveEdge_target _).trans ?_⟩
    · rw [yonedaEquiv_opEdgeMap_coherentNerveOpIso]
      exact congrArg Opposite.op ((coherentNerveEdge_target e.val).symm.trans e.property.2)
    · rw [yonedaEquiv_opEdgeMap_coherentNerveOpIso]
      exact congrArg Opposite.op ((coherentNerveEdge_source e.val).symm.trans e.property.1)⟩

theorem coherentNerveEdgeEquiv_op {x y : B} (e : CoherentNerveEdge x y) :
    coherentNerveEdgeEquiv _ _ e.op = coherentNerveEdgeEquiv x y e := by
  obtain ⟨f, hx, hy⟩ := e
  obtain rfl := (coherentNerveEdge_source f).symm.trans hx
  obtain rfl := (coherentNerveEdge_target f).symm.trans hy
  let s := SSet.yonedaEquiv f
  let s' : cosimplicialThickening.obj ⦋1⦌ ⟶ O B :=
    (NativeCoherentOpposite.revForward ⦋1⦌).comp SSet.{u} (enrichedOppositeFunctor s)
  refine (coherentNerveEdgeEquiv_apply _).trans (Eq.trans ?_ (coherentNerveEdgeEquiv_apply _).symm)
  apply congrArg (SSet.unitHomEquiv (s.obj coherentIntervalSource ⟶[SSet.{u}]
    s.obj coherentIntervalTarget))
  have aux (F : cosimplicialThickening.obj ⦋1⦌ ⟶ O B) (hF : F = s')
      (h₀ : F.obj coherentIntervalSource = .op (s.obj coherentIntervalTarget))
      (h₁ : F.obj coherentIntervalTarget = .op (s.obj coherentIntervalSource)) :
      coherentIntervalPathIso.hom ≫ homMap F h₀ h₁ =
        coherentIntervalPathIso.hom ≫ s'.map coherentIntervalSource coherentIntervalTarget := by
    subst hF
    exact congrArg (coherentIntervalPathIso.hom ≫ ·) (Category.comp_id _)
  refine (aux _ (yonedaEquiv_opEdgeMap_coherentNerveOpIso f) _ _).trans ?_
  refine Eq.trans ?_ (congrArg (coherentIntervalPathIso.hom ≫ ·) (Category.comp_id _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.map _ _) ?_)
  exact SimplicialEnrichedCollage.interval_hom_ext _ _

end Opposite

section NerveUnit

/-- The unit from a simplicial set to the coherent nerve of its realization–singular category. -/
abbrev realizationSingularNerveUnit (A : SSet.{u}) : A ⟶ (N).obj (RS A) :=
  topologicalCoherentRealizationAdjunction.unit.app A

private theorem coherentNerveEdgeEquiv_cast {B : SmallSimplicialCategory.{u}} {c d c' d' : B}
    (hc : c = c') (hd : d = d') (e : CoherentNerveEdge c d) (e' : CoherentNerveEdge c' d')
    (h : e.val = e'.val) (v : 𝟙_ SSet.{u} ⟶ (c ⟶[SSet.{u}] d))
    (hv : coherentNerveEdgeEquiv c d e = SSet.unitHomEquiv _ v) :
    coherentNerveEdgeEquiv c' d' e' =
      SSet.unitHomEquiv _ (v ≫ eqToHom (by rw [hc, hd])) := by
  subst hc hd
  obtain rfl := Subtype.ext h
  rw [eqToHom_refl, Category.comp_id]
  exact hv

private theorem coherentNerveVertexEquiv_unit {A : SSet.{u}} (x : A _⦋0⦌) :
    coherentNerveVertexEquiv (coherentRealization.obj A)
      ((coherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x := by
  rw [coherentNerveVertexEquiv_apply]
  refine (congrArg (coherentRealizationAdjunction.counit.app _).obj
    (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
      (coherentRealizationAdjunction.unit.app A) x).symm).trans ?_
  exact congrArg (fun G : coherentRealization.obj A ⟶ coherentRealization.obj A ↦ G.obj
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x))
    (coherentRealizationAdjunction.left_triangle_components A)

private theorem yonedaEquiv_δ_one_comp {X : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) = _
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]

private theorem yonedaEquiv_δ_zero_comp {X : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) = _
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]

private def realizedIntervalNerveEdge : CoherentNerveEdge
    (C := coherentRealization.obj (Δ[1] : SSet.{u}))
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
      (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  ⟨coherentRealizationAdjunction.unit.app _,
    (congrArg (coherentNerveVertexEquiv _) (yonedaEquiv_δ_one_comp _)).trans
      (coherentNerveVertexEquiv_unit _),
    (congrArg (coherentNerveVertexEquiv _) (yonedaEquiv_δ_zero_comp _)).trans
      (coherentNerveVertexEquiv_unit _)⟩

private theorem coherentNerveEdgeEquiv_realizedIntervalNerveEdge :
    coherentNerveEdgeEquiv _ _ realizedIntervalNerveEdge.{u} =
      SSet.unitHomEquiv _ realizedIntervalPoint := by
  obtain ⟨w, hw⟩ := (SSet.unitHomEquiv _).surjective
    (coherentNerveEdgeEquiv _ _ realizedIntervalNerveEdge.{u})
  rw [← hw]
  exact congrArg _ ((isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide)).hom_ext _ _)

/-- The edge of the coherent nerve of the realization–singular category given by an edge. -/
def realizationSingularNerveEdge {A : SSet.{u}} {x y : A _⦋0⦌} (e : Edge x y) :
    CoherentNerveEdge (C := RS A) (printedYonedaObject x) (printedYonedaObject y) :=
  ⟨SSet.yonedaEquiv.symm e.edge ≫ realizationSingularNerveUnit A,
    (congrArg (coherentNerveVertexEquiv _) ((yonedaEquiv_δ_one_comp _).trans
      (congrArg ((realizationSingularNerveUnit A).app _) (edgeMap_source e)))).trans
        (printedYonedaObject_unit x),
    (congrArg (coherentNerveVertexEquiv _) ((yonedaEquiv_δ_zero_comp _).trans
      (congrArg ((realizationSingularNerveUnit A).app _) (edgeMap_target e)))).trans
        (printedYonedaObject_unit y)⟩

theorem coherentNerveEdgeEquiv_realizationSingularNerveEdge {A : SSet.{u}} {x y : A _⦋0⦌}
    (e : Edge x y) :
    coherentNerveEdgeEquiv _ _ (realizationSingularNerveEdge e) =
      SSet.unitHomEquiv _ (singularEdgePoint e) := by
  let t : (Δ[1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm e.edge
  let F : coherentRealization.obj (Δ[1] : SSet.{u}) ⟶ RS A :=
    coherentRealization.map t ≫ realizationSingularUnit A
  have hval : (realizedIntervalNerveEdge.map F).val = (realizationSingularNerveEdge e).val := by
    change coherentRealizationAdjunction.unit.app _ ≫ (N).map F = t ≫ realizationSingularNerveUnit A
    refine (congrArg (_ ≫ ·) ((N).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coherentRealizationAdjunction.unit.naturality t).symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (topologicalUnit_eq A).symm)
  have hmap := coherentNerveEdgeEquiv_naturality F realizedIntervalNerveEdge
  rw [coherentNerveEdgeEquiv_realizedIntervalNerveEdge] at hmap
  have h₀ := (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso t
    (stdSimplex.obj₀Equiv.symm 0)).trans (congrArg _ (edgeMap_source e))
  have h₁ := (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso t
    (stdSimplex.obj₀Equiv.symm 1)).trans (congrArg _ (edgeMap_target e))
  refine (coherentNerveEdgeEquiv_cast (B := RS A) h₀ h₁ (realizedIntervalNerveEdge.map F) _ hval
    (realizedIntervalPoint ≫ F.map _ _) hmap).trans ?_
  apply congrArg (SSet.unitHomEquiv _)
  have hF := RightMappingComparison.homMap_comp (F := coherentRealization.map t)
    (G := realizationSingularUnit A) (H := F) rfl h₀ h₁ rfl rfl h₀ h₁
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (realizedIntervalPoint ≫ ·) hF.symm) ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m ↦ realizedIntervalPoint ≫ _ ≫ m) (Category.comp_id _)

end NerveUnit

section Diagrams

/-- The unit of the opposite of `A`, with values in the coherent nerve of the opposite of the
realization–singular category of `A`. -/
def oppositeNerveUnit (A : SSet.{u}) : A.op ⟶ (N).obj (O (RS A)) :=
  opFunctor.map (realizationSingularNerveUnit A) ≫ (coherentNerveOpIso _).hom

theorem realizationSingularCategory_kanComplex (A : SSet.{u}) (a b : RS A) :
    (a ⟶[SSet.{u}] b).KanComplex :=
  rsKan A a b

variable {A B K K' : SSet.{u}}

theorem realizationSingularNerveUnit_naturality (f : A ⟶ B) :
    f ≫ realizationSingularNerveUnit B =
      realizationSingularNerveUnit A ≫ (N).map (realizationSingularFunctor f) :=
  topologicalCoherentRealizationAdjunction.unit.naturality f

theorem oppositeNerveUnit_naturality (f : A ⟶ B) :
    opFunctor.map f ≫ oppositeNerveUnit B =
      oppositeNerveUnit A ≫
        (N).map (NativeCoherentOpposite.opHom (realizationSingularFunctor f)) := by
  rw [oppositeNerveUnit, oppositeNerveUnit, Category.assoc,
    ← reverseNerve_naturality (realizationSingularFunctor f), ← Category.assoc, ← Functor.map_comp,
    realizationSingularNerveUnit_naturality, Functor.map_comp, Category.assoc]

/-- The diagram of spaces `k ↦ Map_A(a k, b k)` given by maps `a : K ⟶ Aᵒᵖ` and `b : K ⟶ A`. -/
def mappingSpaceDiagram (a : K ⟶ A.op) (b : K ⟶ A) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u} :=
  nerveHomDiagram (realizationSingularCategory_kanComplex A) (a ≫ oppositeNerveUnit A)
    (b ≫ realizationSingularNerveUnit A)

theorem map_mappingSpaceDiagram (r : K' ⟶ K) (a : K ⟶ A.op) (b : K ⟶ A) :
    (SSet.uliftFunctor.{u + 1, u}).map r ≫ mappingSpaceDiagram a b =
      mappingSpaceDiagram (r ≫ a) (r ≫ b) := by
  rw [mappingSpaceDiagram, map_nerveHomDiagram, ← Category.assoc, ← Category.assoc]
  rfl

/-- The two-variable Yoneda map is the diagram of mapping spaces for the two projections. -/
theorem printedYonedaMap_eq_mappingSpaceDiagram (A : SSet.{u}) :
    printedYonedaMap A = mappingSpaceDiagram (fst A.op A) (snd A.op A) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  exact printedYonedaMap_simplex A d s

/-- The opposite of a cylinder `h : K × Δ¹ ⟶ A`, with the interval reversed. -/
def oppositeReversedCylinder (h : K ⊗ Δ[1] ⟶ A) : K.op ⊗ Δ[1] ⟶ A.op :=
  K.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map h

private theorem oppositeReversedCylinder_edge (h : K ⊗ Δ[1] ⟶ A) (k : K _⦋0⦌) :
    lift (SSet.const (SSet.opObjEquiv.symm k)) (𝟙 _) ≫ oppositeReversedCylinder h =
      opEdgeMap (lift (SSet.const k) (𝟙 _) ≫ h) := by
  rw [opEdgeMap_comp]
  exact (Category.assoc _ _ _).symm

private theorem oppositeReversedCylinder_zero (h : K ⊗ Δ[1] ⟶ A) :
    coherentCylinderEndpoint K.op 0 ≫ oppositeReversedCylinder h =
      opFunctor.map (coherentCylinderEndpoint K 1 ≫ h) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ opFunctor.map h) ?_)
    (opFunctor.map_comp _ _).symm)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)

private theorem oppositeReversedCylinder_one (h : K ⊗ Δ[1] ⟶ A) :
    coherentCylinderEndpoint K.op 1 ≫ oppositeReversedCylinder h =
      opFunctor.map (coherentCylinderEndpoint K 0 ≫ h) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ opFunctor.map h) ?_)
    (opFunctor.map_comp _ _).symm)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)

private theorem spacesEdgeOfHom_homMap {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) {a b : A} {c d : B} (p : F.obj a = c)
    (q : F.obj b = d) :
    (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] b, hA _ _⟩) (Y := ⟨F.obj a ⟶[SSet.{u}] F.obj b, hB _ _⟩)
      (ObjectProperty.homMk (F.map a b))).edge =
    (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] b, hA _ _⟩) (Y := ⟨c ⟶[SSet.{u}] d, hB _ _⟩)
      (ObjectProperty.homMk (homMap F p q))).edge := by
  subst p q
  exact congrArg (fun m ↦ (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] b, hA _ _⟩)
    (Y := ⟨F.obj a ⟶[SSet.{u}] F.obj b, hB _ _⟩) (ObjectProperty.homMk m)).edge)
    (Category.comp_id _).symm

private theorem hasHomotopyInverse_of_isIso_map {X Y : KanCat.{u}} (m : X ⟶ Y)
    (h : IsIso ((Q).map m.hom)) : HasSimplicialHomotopyInverse m.hom := by
  have : X.obj.KanComplex := X.property
  have : Y.obj.KanComplex := Y.property
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan m.hom).1
  let W := simplicialGeometricWeakEquivalences.{u}
  have hK : W.IsInvertedBy toKanHomotopyCategory.{u} := Localization.inverts _ W
  exact (NatIso.isIso_map_iff (Localization.fac toKanHomotopyCategory.{u} hK Q) m.hom).1
    (Functor.map_isIso (Localization.lift toKanHomotopyCategory.{u} hK Q) ((Q).map m.hom))

private theorem oppositeNerveUnit_vertex (x : A _⦋0⦌) :
    (oppositeNerveUnit A).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      (coherentNerveVertexEquiv (O (RS A))).symm (op (printedYonedaObject x)) := by
  apply (Equiv.eq_symm_apply _).2
  refine (coherentNerveVertexEquiv_eval _).trans (Eq.trans ?_
    (congrArg op (printedYonedaObject_unit x)))
  exact congrArg op (coherentNerveVertexEquiv_eval _).symm

private theorem realizationSingularNerveUnit_vertex (x : A _⦋0⦌) :
    (realizationSingularNerveUnit A).app (op ⦋0⦌) x =
      (coherentNerveVertexEquiv (RS A)).symm (printedYonedaObject x) :=
  (Equiv.eq_symm_apply _).2 (printedYonedaObject_unit x)

/-- The first cylinder applies the original right adjoint to the mapping spaces. -/
def adjunctionMappingSpaceActionCylinder {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C)
    (a : K ⟶ C.op) (b : K ⟶ D) :
    (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ Δ[1]) ⟶ spaces.{u} :=
  nerveHomTransformation (realizationSingularFunctor g)
    (realizationSingularCategory_kanComplex D) (realizationSingularCategory_kanComplex C)
    ((a ≫ opFunctor.map f) ≫ oppositeNerveUnit D) (b ≫ realizationSingularNerveUnit D)

/-- The second cylinder precomposes with the original adjunction unit. -/
def AdjunctionUnitTransformation.mappingSpacePrecompositionCylinder {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (a : K ⟶ C.op) (b : K ⟶ D) :
    (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ Δ[1]) ⟶ spaces.{u} :=
  mappingSpaceDiagram (a ▷ _ ≫ oppositeReversedCylinder η.h) (fst K Δ[1] ≫ b ≫ g)

/-- The two literal cylinders have the same intermediate diagram. -/
theorem AdjunctionUnitTransformation.mappingSpaceCylinders_endpoints {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (a : K ⟶ C.op) (b : K ⟶ D) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let h₁ := adjunctionMappingSpaceActionCylinder f g a b
    let h₂ := η.mappingSpacePrecompositionCylinder a b
    L.map (coherentCylinderEndpoint K 0) ≫ h₁ = mappingSpaceDiagram (a ≫ opFunctor.map f) b ∧
    L.map (coherentCylinderEndpoint K 1) ≫ h₁ =
      mappingSpaceDiagram (a ≫ opFunctor.map (f ≫ g)) (b ≫ g) ∧
    L.map (coherentCylinderEndpoint K 0) ≫ h₂ =
      mappingSpaceDiagram (a ≫ opFunctor.map (f ≫ g)) (b ≫ g) ∧
    L.map (coherentCylinderEndpoint K 1) ≫ h₂ = mappingSpaceDiagram a (b ≫ g) := by
  dsimp only [adjunctionMappingSpaceActionCylinder, AdjunctionUnitTransformation.mappingSpacePrecompositionCylinder]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nerveHomTransformation_source _ _ _ _ _
  · refine (nerveHomTransformation_target _ _ _ _ _).trans ?_
    rw [mappingSpaceDiagram, Category.assoc, Category.assoc, ← oppositeNerveUnit_naturality,
      Category.assoc, ← realizationSingularNerveUnit_naturality, Functor.map_comp, Category.assoc,
      Category.assoc]
    rfl
  · refine (map_mappingSpaceDiagram _ _ _).trans ?_
    have h : coherentCylinderEndpoint C 1 ≫ η.h = f ≫ g := η.h₁
    rw [reassoc_of% endpoint_whisker a 0, oppositeReversedCylinder_zero, h,
      coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · refine (map_mappingSpaceDiagram _ _ _).trans ?_
    have h : coherentCylinderEndpoint C 0 ≫ η.h = 𝟙 C := η.h₀
    rw [reassoc_of% endpoint_whisker a 1, oppositeReversedCylinder_one, h, coherentCylinderEndpoint,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    exact congrArg (mappingSpaceDiagram · _)
      ((congrArg (a ≫ ·) (opFunctor.map_id C)).trans (Category.comp_id a))

set_option maxHeartbeats 500000 in
/-- At each parameter vertex the comparison cylinders are the Kan maps given
by the right adjoint and by precomposition with the original unit edge. -/
theorem AdjunctionUnitTransformation.mappingSpaceCylinders_at {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (a : K ⟶ C.op) (b : K ⟶ D) (k : K _⦋0⦌) :
    let x : C _⦋0⦌ := SSet.opObjEquiv (a.app (op ⦋0⦌) k)
    let y : D _⦋0⦌ := b.app (op ⦋0⦌) k
    let X : KanCat.{u} := ⟨printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y,
      realizationSingularCategory_kanComplex D _ _⟩
    let Y : KanCat.{u} := ⟨printedYonedaObject (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ⟶[SSet.{u}]
      printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
    let Z : KanCat.{u} := ⟨printedYonedaObject x ⟶[SSet.{u}]
      printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
    let m₁ : X ⟶ Y := ObjectProperty.homMk (homMap (realizationSingularFunctor g)
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y))
    let m₂ : Y ⟶ Z := ObjectProperty.homMk
      (precomposeVertex (singularEdgePoint (η.component x)) _)
    (adjunctionMappingSpaceActionCylinder f g a b).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) = (spacesEdgeOfHom m₁).edge ∧
      (η.mappingSpacePrecompositionCylinder a b).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) = (spacesEdgeOfHom m₂).edge := by
  let x : C _⦋0⦌ := SSet.opObjEquiv (a.app (op ⦋0⦌) k)
  let y : D _⦋0⦌ := b.app (op ⦋0⦌) k
  dsimp only [adjunctionMappingSpaceActionCylinder, AdjunctionUnitTransformation.mappingSpacePrecompositionCylinder]
  constructor
  · refine (nerveHomTransformation_edge _ _ _ _ _ k (printedYonedaObject (f.app (op ⦋0⦌) x))
      (printedYonedaObject y) ?_ ?_).trans (spacesEdgeOfHom_homMap _ _ _ _ _)
    · exact oppositeNerveUnit_vertex (f.app (op ⦋0⦌) x)
    · exact realizationSingularNerveUnit_vertex y
  · let r : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] := lift (SSet.const k) (𝟙 _)
    let e := realizationSingularNerveEdge (η.component x)
    have hr : r ≫ a ▷ _ ≫ oppositeReversedCylinder η.h =
        opEdgeMap (SSet.yonedaEquiv.symm (η.component x).edge) := by
      rw [η.component_yoneda, ← oppositeReversedCylinder_edge, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rfl
    have hr' : (r ≫ a ▷ _ ≫ oppositeReversedCylinder η.h) ≫ oppositeNerveUnit C = e.op.val := by
      rw [hr, oppositeNerveUnit, ← Category.assoc, ← opEdgeMap_comp]
      rfl
    have hs : (r ≫ fst K Δ[1] ≫ b ≫ g) ≫ realizationSingularNerveUnit C =
        SSet.const ((coherentNerveVertexEquiv (RS C)).symm
          (printedYonedaObject (g.app (op ⦋0⦌) y))) := by
      rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (realizationSingularNerveUnit_vertex (g.app (op ⦋0⦌) y))
    have h := (map_mappingSpaceDiagram r (a ▷ _ ≫ oppositeReversedCylinder η.h)
      (fst K Δ[1] ≫ b ≫ g)).trans (congrArg₂ (nerveHomDiagram _) hr' hs)
    refine (congrArg (fun m ↦ m.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) h).trans ?_
    exact nerveHomDiagram_edge_precompose _ _ e.op (singularEdgePoint (η.component x))
      ((coherentNerveEdgeEquiv_op e).trans
        (coherentNerveEdgeEquiv_realizationSingularNerveEdge (η.component x)))

/-- The composite of the two literal cylinders as a morphism of space
diagrams, before using the unit condition to invert it. -/
def AdjunctionUnitTransformation.mappingSpaceCylinderClass {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (a : K ⟶ C.op) (b : K ⟶ D) :
    let V := functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj K) spaces.{u}
    HomotopyCategory.mk (V.symm (mappingSpaceDiagram (a ≫ opFunctor.map f) b)) ⟶
      HomotopyCategory.mk (V.symm (mappingSpaceDiagram a (b ≫ g))) :=
  let h := η.mappingSpaceCylinders_endpoints a b
  let E₁ := (functorSimplicialSetEdgeEquiv _ _).symm (liftedHomotopy _ h.1 h.2.1)
  let E₂ := (functorSimplicialSetEdgeEquiv _ _).symm (liftedHomotopy _ h.2.2.1 h.2.2.2)
  homMk E₁ ≫ homMk E₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The evaluated class of the two cylinders is the class of the literal
unit mapping-space map, with the vertex identifications of the original
singular mapping-space models. -/
theorem AdjunctionUnitTransformation.mappingSpaceCylinderClass_at {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (a : K ⟶ C.op) (b : K ⟶ D) (k : K _⦋0⦌) :
    let P := (SSet.uliftFunctor.{u + 1, u}).obj K
    let V := functorSimplicialSetVertexEquiv P spaces.{u}
    let E := PointwiseIsomorphisms.evaluation P spaces.{u} (ULift.up k)
    let x := SSet.opObjEquiv (a.app (op ⦋0⦌) k)
    let y := b.app (op ⦋0⦌) k
    let X : KanCat.{u} := ⟨printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y,
      realizationSingularCategory_kanComplex D _ _⟩
    let Z : KanCat.{u} := ⟨printedYonedaObject x ⟶[SSet.{u}]
      printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
    let m : X ⟶ Z := ObjectProperty.homMk (unitMappingSpaceMap η x y)
    ∃ (hs : E.app (op ⦋0⦌) (V.symm (mappingSpaceDiagram (a ≫ opFunctor.map f) b)) = spaces.ofKan X)
      (ht : E.app (op ⦋0⦌) (V.symm (mappingSpaceDiagram a (b ≫ g))) = spaces.ofKan Z),
      (mapHomotopyCategory E).map (η.mappingSpaceCylinderClass a b) =
        eqToHom (congrArg HomotopyCategory.mk hs) ≫ homMk (spacesEdgeOfHom m) ≫
          eqToHom (congrArg HomotopyCategory.mk ht.symm) := by
  let P := (SSet.uliftFunctor.{u + 1, u}).obj K
  let E := PointwiseIsomorphisms.evaluation P spaces.{u} (ULift.up k)
  let h := η.mappingSpaceCylinders_endpoints a b
  let E₁ := (functorSimplicialSetEdgeEquiv _ _).symm (liftedHomotopy _ h.1 h.2.1)
  let E₂ := (functorSimplicialSetEdgeEquiv _ _).symm (liftedHomotopy _ h.2.2.1 h.2.2.2)
  let x : C _⦋0⦌ := SSet.opObjEquiv (a.app (op ⦋0⦌) k)
  let y : D _⦋0⦌ := b.app (op ⦋0⦌) k
  let X : KanCat.{u} := ⟨printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y,
    realizationSingularCategory_kanComplex D _ _⟩
  let Y : KanCat.{u} := ⟨printedYonedaObject (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let Z : KanCat.{u} := ⟨printedYonedaObject x ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let m₁ : X ⟶ Y := ObjectProperty.homMk (homMap (realizationSingularFunctor g)
    (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y))
  let m₂ : Y ⟶ Z := ObjectProperty.homMk
    (precomposeVertex (singularEdgePoint (η.component x)) _)
  obtain ⟨he₁, he₂⟩ := η.mappingSpaceCylinders_at a b k
  have h₁ : (E₁.map E).edge = (spacesEdgeOfHom m₁).edge :=
    (map_evaluation_edge _ _).trans (Eq.trans rfl he₁)
  have h₂ : (E₂.map E).edge = (spacesEdgeOfHom m₂).edge :=
    (map_evaluation_edge _ _).trans (Eq.trans rfl he₂)
  obtain ⟨hs, ht, hc⟩ := homMk_comp_transport_of_edge_eq _ _ _ _ h₁ h₂
  refine ⟨hs, ht, ?_⟩
  change (mapHomotopyCategory E).map (homMk E₁ ≫ homMk E₂) = _
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, hc,
    ← homMk_spacesEdgeOfHom_comp]
  rfl

/-- When the given transformation is a unit, the existing comparison is
invertible, with its class specified by the original cylinders. -/
theorem AdjunctionUnitTransformation.mappingSpaceCylinderClass_isIso {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (a : K ⟶ C.op) (b : K ⟶ D) :
    IsIso (η.mappingSpaceCylinderClass a b) := by
  unfold AdjunctionUnitTransformation.mappingSpaceCylinderClass
  let h := η.mappingSpaceCylinders_endpoints a b
  refine isIso_liftedHomotopies_comp (adjunctionMappingSpaceActionCylinder f g a b)
    (η.mappingSpacePrecompositionCylinder a b) h.1 h.2.1 h.2.2.1 h.2.2.2 ?_
  intro k
  let x : C _⦋0⦌ := SSet.opObjEquiv (a.app (op ⦋0⦌) k)
  let y : D _⦋0⦌ := b.app (op ⦋0⦌) k
  let X : KanCat.{u} := ⟨printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y,
    realizationSingularCategory_kanComplex D _ _⟩
  let Y : KanCat.{u} := ⟨printedYonedaObject (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let Z : KanCat.{u} := ⟨printedYonedaObject x ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let m₁ : X ⟶ Y := ObjectProperty.homMk (homMap (realizationSingularFunctor g)
    (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y))
  let m₂ : Y ⟶ Z := ObjectProperty.homMk
    (precomposeVertex (singularEdgePoint (η.component x)) _)
  obtain ⟨he₁, he₂⟩ := η.mappingSpaceCylinders_at a b k
  refine ⟨_, _, _, spacesEdgeOfHom m₁, spacesEdgeOfHom m₂, he₁, he₂, ?_⟩
  rw [← homMk_spacesEdgeOfHom_comp]
  exact isIso_homMk_spacesEdgeOfHom _
    (hasHomotopyInverse_of_isIso_map _ (isIso_unitMappingSpaceMap η hη x y))

/-- Let `f : C ⟶ D` be left adjoint to `g : D ⟶ C`. For all maps `a : K ⟶ Cᵒᵖ` and `b : K ⟶ D`,
the diagrams of spaces `Map_D(f (a -), b -)` and `Map_C(a -, g (b -))` are homotopic. -/
theorem AdjunctionUnitTransformation.areHomotopic_mappingSpaceDiagram {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (a : K ⟶ C.op) (b : K ⟶ D) :
    AreHomotopic (mappingSpaceDiagram (a ≫ opFunctor.map f) b)
      (mappingSpaceDiagram a (b ≫ g)) := by
  let : IsIso (η.mappingSpaceCylinderClass a b) := η.mappingSpaceCylinderClass_isIso hη a b
  exact ⟨asIso (η.mappingSpaceCylinderClass a b)⟩

end Diagrams

end

end HigherToposTheory
