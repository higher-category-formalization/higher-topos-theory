module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexFiberEquivalences
public import HigherToposTheory.Chapter3.MarkedStraighteningQuillenAdjunction
import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningQuillenAdjunction
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem exists_markedMappingSimplexApproximation {n : ℕ}
    (Y : MarkedSSetOver (Δ[n] : SSet.{u})) (hY : IsCartesianFibrant Y) :
    ∃ (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (a : markedCartesianMappingSimplexOver D ⟶ Y),
      IsCartesianEquivalence a := by
  obtain ⟨Z, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1 hY
  obtain ⟨D, q, hq⟩ := exists_cartesianMappingSimplexQuasiEquivalence hp
  let a := markedCartesianMappingSimplexComparison hq
  have ha : IsCartesianEquivalence a := isCartesianEquivalence_markedCartesianMappingSimplexComparison hq
  have e' : MarkedSSetOver.mk (natural p ((isCartesianFibration_iff_shared p).2 hq.cartesian)) p ≅ Y :=
    e.symm
  exact ⟨D, a ≫ e'.hom, (cartesianEquivalences _).comp_mem _ _ ha (isCartesianEquivalence_of_isIso _)⟩

private theorem pointwise_fibration_of_projective
    {B : SmallSimplicialCategory.{u}}
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {F G : MarkedSimplicialPresheafDiagram B} {p : F ⟶ G}
    (hp : projectiveFibrations B p) (b : B) :
    Fibration (component p b) := by
  rw [fibration_iff, ← rlp_eq_of_wfs (trivialCofibrations MarkedSSet.{u}) (fibrations MarkedSSet.{u})]
  change ((HomotopicalAlgebra.cofibrations MarkedSSet.{u} ⊓ weakEquivalences MarkedSSet.{u}).rlp)
    (component p b)
  rw [hC, hW, inf_comm]
  exact hp b

/-- This direction of the simplex criterion uses only the indicated model
classes, through the original marked mapping simplex approximation. -/
theorem isCartesianEquivalence_transpose_overSimplex
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {n : ℕ}
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u})))]
    (hFB : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      projectiveFibrations _)
    (hWB : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
      (f : F ⟶ G), WeakEquivalence f ↔ ∀ b, absoluteCartesianEquivalences (component f b))
    {X : MarkedSSetOver (Δ[n] : SSet.{u})}
    {F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
    (f : (coherentMarkedStraighteningFunctor (𝟙 _)).obj X ⟶ F)
    (hF : IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F))
    (hFV : ∀ b, IsFibrant (F.value b))
    (hf : WeakEquivalence f) :
    IsCartesianEquivalence ((coherentMarkedStraighteningAdjunction (𝟙 _)).homEquiv _ F f) := by
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let St := coherentMarkedStraighteningFunctor φ
  let Un := coherentMarkedUnstraighteningFunctor φ
  let adj := coherentMarkedStraighteningAdjunction φ
  let R := markedAnodyneReplacement (Δ[n] : SSet.{u})
  let η := (markedAnodyneReplacementUnit (Δ[n] : SSet.{u})).app X
  let g := adj.homEquiv X F f
  have hη : IsCartesianEquivalence η :=
    isCartesianEquivalence_of_markedAnodyne _ (markedAnodyneReplacementUnit_markedAnodyne X)
  obtain ⟨g', hg'⟩ := hF η (markedAnodyne_le_cofibrations _ (markedAnodyneReplacementUnit_markedAnodyne X)) hη g
  let f' := (adj.homEquiv (R.obj X) F).symm g'
  have hfade : St.map η ≫ f' = f := by
    change St.map η ≫ (adj.homEquiv _ F).symm g' = f
    rw [← adj.homEquiv_naturality_left_symm, hg']
    exact (adj.homEquiv X F).symm_apply_apply f
  have := coherentMarkedStraightening_weakEquivalence φ hFB η hη
  have hWeak : WeakEquivalence f' := (weakEquivalence_precomp_iff (St.map η) f').1 (hfade.symm ▸ hf)
  obtain ⟨D, a, ha⟩ := exists_markedMappingSimplexApproximation (R.obj X) (replacement_fibrant (X := X))
  have := coherentMarkedStraightening_weakEquivalence φ hFB a ha
  have hComp : WeakEquivalence (St.map a ≫ f') := inferInstance
  have hab := isCartesianEquivalence_transpose_of_markedMappingSimplex_pointwise hC hW D
    (St.map a ≫ f') hF hFV ((hWB _).1 hComp)
  have hEq : adj.homEquiv _ F (St.map a ≫ f') = a ≫ g' := by
    rw [adj.homEquiv_naturality_left]
    exact congrArg (a ≫ ·) ((adj.homEquiv (R.obj X) F).apply_symm_apply g')
  change IsCartesianEquivalence g
  exact hg' ▸ (cartesianEquivalences _).comp_mem _ _ hη
    ((cartesianEquivalences _).of_precomp _ _ ha (hEq ▸ hab))

private def isTerminal_constantMarkedDiagram {B : SmallSimplicialCategory.{u}} :
    IsTerminal (constant (B := B) (sharp.obj (Δ[0] : SSet.{u}))) := by
  refine IsTerminal.ofUniqueHom (fun F ↦ ⟨
    SimplicialPresheaf.Transformation.ofAction
      (fun x ↦ stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value x))
      (fun _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _),
    fun _ _ _ ↦ trivial⟩) (fun F f ↦ ?_)
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  exact fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem weakEquivalent_vertexSurjection {S : SSet.{u}} (b : coherentRealization.obj S) :
    ∃ v : straighteningBasePoint.{u} ⟶ S,
      (coherentRealization.map v ≫ 𝟙 _).obj straighteningPointObject = b := by
  let v := SSet.yonedaEquiv.symm (coherentRealizationObjectsIso.hom.app S b)
  refine ⟨v, ?_⟩
  rw [Category.comp_id, pointObject_map, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app S) b

private theorem original_fibrant_comparisons
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    (F : MarkedSimplicialPresheafDiagram B) [IsFibrant F] :
    IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor φ).obj F) ∧
      ∀ b, IsFibrant (F.value b) := by
  let hT : IsTerminal (constant (B := B) (sharp.obj (Δ[0] : SSet.{u}))) := isTerminal_constantMarkedDiagram
  have hp : projectiveFibrations B (hT.from F) := by
    rw [← hFB, ← fibration_iff, ← isFibrant_iff_of_isTerminal (hT.from F) hT]
    infer_instance
  refine ⟨coherentMarkedUnstraightening_isCartesianFibrant φ hT hp, fun b ↦ ?_⟩
  have hFib := pointwise_fibration_of_projective hC hW hp b
  exact (isFibrant_iff_of_isTerminal (component (hT.from F) b) isTerminalSharpPoint).2 hFib

private theorem unstraightening_reflects_fibrant_equivalence
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {S : SSet.{u}}
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hFB : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveFibrations _)
    (hWB : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
      (f : F ⟶ G), WeakEquivalence f ↔ ∀ b, absoluteCartesianEquivalences (component f b))
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} [IsFibrant F] [IsFibrant G]
    (f : F ⟶ G) :
    IsCartesianEquivalence ((coherentMarkedUnstraighteningFunctor (𝟙 _)).map f) ↔ WeakEquivalence f := by
  obtain ⟨hF, hFV⟩ := original_fibrant_comparisons hC hW (𝟙 _) hFB F
  obtain ⟨hG, hGV⟩ := original_fibrant_comparisons hC hW (𝟙 _) hFB G
  rw [coherentMarkedUnstraightening_cartesianEquivalence_iff_vertexLabels _ hC hW f hF hG hFV hGV, hWB]
  constructor
  · intro h b
    obtain ⟨v, rfl⟩ := weakEquivalent_vertexSurjection b
    exact h v
  · exact fun h v ↦ h _

open FibrantObject.HoCat in
/-- HTT Proposition 3.2.3.4 under the exact source and enriched projective
model classes, for the original marked adjunction over the standard simplex. -/
theorem coherentMarkedStraightening_simplex_weakEquivalenceCriterion
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (n : ℕ)
    [ModelCategory (MarkedSSetOver (Δ[n] : SSet.{u}))]
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u})))]
    (hWS : weakEquivalences (MarkedSSetOver (Δ[n] : SSet.{u})) = cartesianEquivalences _)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      projectiveFibrations _)
    (hWB : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
      (f : F ⟶ G), WeakEquivalence f ↔ ∀ b, absoluteCartesianEquivalences (component f b))
    (hQ : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction
      (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))))) :
    hQ.WeakEquivalenceCriterion := by
  intro X F _ _ g
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let St := coherentMarkedStraighteningFunctor φ
  let Un := coherentMarkedUnstraighteningFunctor φ
  let adj := coherentMarkedStraighteningAdjunction φ
  let f := (adj.homEquiv X F).symm g
  obtain ⟨hF, hFV⟩ := original_fibrant_comparisons hC hW φ hFB F
  have forward (F' : MarkedSimplicialPresheafDiagram _) [IsFibrant F']
      (v : St.obj X ⟶ F') [WeakEquivalence v] : IsCartesianEquivalence (adj.homEquiv X F' v) := by
    obtain ⟨hF', hFV'⟩ := original_fibrant_comparisons hC hW φ hFB F'
    exact isCartesianEquivalence_transpose_overSimplex hC hW hFB hWB v hF' hFV' inferInstance
  have hgg : adj.homEquiv X F f = g := (adj.homEquiv X F).apply_symm_apply g
  constructor
  · intro hg
    let V := resolutionObj (St.obj X)
    let i : St.obj X ⟶ V := iResolutionObj (St.obj X)
    have h : CommSq f i (terminal.from F) (terminal.from V) := ⟨Subsingleton.elim _ _⟩
    let k : V ⟶ F := h.lift
    have hk : i ≫ k = f := h.fac_left
    have hAdj : adj.homEquiv X V i ≫ Un.map k = g := by
      rw [← adj.homEquiv_naturality_right, hk, hgg]
    have hI : IsCartesianEquivalence (adj.homEquiv X V i) := forward V i
    have hU : IsCartesianEquivalence (Un.map k) := (cartesianEquivalences _).of_precomp _ _ hI
      (hAdj.symm ▸ (show (cartesianEquivalences _) g from hWS ▸ (weakEquivalence_iff _).1 hg))
    have := (unstraightening_reflects_fibrant_equivalence hC hW hFB hWB k).1 hU
    change WeakEquivalence f
    rw [← hk]
    infer_instance
  · intro hf
    let := hf
    exact (weakEquivalence_iff _).2 (hWS.symm ▸ (hgg ▸ forward F f))


/-- The original marked Quillen adjunction over a standard simplex induces
an equivalence on the chosen homotopy localizations. -/
theorem coherentMarkedStraightening_simplex_leftDerived_isEquivalence
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (n : ℕ)
    [ModelCategory (MarkedSSetOver (Δ[n] : SSet.{u}))]
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u})))]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[n] : SSet.{u})) = cofibrationsOver _)
    (hWS : weakEquivalences (MarkedSSetOver (Δ[n] : SSet.{u})) = cartesianEquivalences _)
    (hCB : HomotopicalAlgebra.cofibrations
      (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      projectiveCofibrations _)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      projectiveFibrations _)
    (hWB : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
      (f : F ⟶ G), WeakEquivalence f ↔ ∀ b, absoluteCartesianEquivalences (component f b)) :
    (coherentMarkedStraightening_isQuillenAdjunction
      (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))) hCS hWS hCB hFB).leftDerived.IsEquivalence :=
  let hQ := coherentMarkedStraightening_isQuillenAdjunction
    (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))) hCS hWS hCB hFB
  hQ.left_isEquivalence_iff_criterion.2
    (coherentMarkedStraightening_simplex_weakEquivalenceCriterion hC hW n hWS hFB hWB hQ)


end

end HigherToposTheory
