module

import all Examples.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Assembled positive moving witnesses and negative controls (`EtaleRepresentabilityAssembly`)

This example file uses narrow imports only (never `import HigherToposTheory`) and exercises the
unified Unit A + Unit B assembly (`HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly`,
toward HTT Lemma `6.3.5.25`) at a symbolic universe `u`:

1. **Chosen-lift positive moving witness (`exists_etaleRepresentability_of_chosenLift`,
   `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedPrismData`, and
   `isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData`)**:
   On `α = constFinalLTopEdge.{u}` (`1 ⟶ 1` in `lTopSheaves.{u}`), we unconditionally construct
   both `EtaleMarkedPrismData` and `EtaleMarkedCoherentPrismData` (using `mem_LTop_vertex_iff`,
   `IsInfinityTopos.nonempty_geometricMorphism_to_spaces`, `baseChangeRepEdge`, and an explicit
   simplicial prism collapse `Δ[2] ⊗ Δ[1] ⟶ Δ[2]`), and extract:
   - `IsEquivalenceEdge` on `m.hom`, pointwise equivalence at every ∞-topos `v ∈ LTop`,
     automatic sheafhood `IsLTopSheaf`, and `AreHomotopic`,
   - moving objectwise fiber transport along `sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`,
   - and `exists_etaleFiberData_of_point` starting from a single point at a final object of `spaces`.
   (Because `constFinalLTopEdge` has contractible fiber `1`, this witness cannot by itself
   distinguish the tautological generator lift from arbitrary lifts; see the two-point constant
   endomorphism remark in `EtaleRepresentabilityAssembly` and the `Deg ⟶ 1` negative control.)
2. **Non-invertible universal sheaf morphism `degenerateToTerminalEdge : Deg ⟶ 1`**:
   Exercises `exists_etaleFiberData`, `EtaleFiberData.transport` along the moving geometric
   morphism `emptySliceToSpaces : spaces_{/∅} ⟶ spaces`, `EtaleTransportData.objectwiseFiberIso`,
   `EtaleTransportData.directImageEval_edge`, `EtaleTransportData.exists_commonCospanComparison`,
   and `EtaleTransportData.tautological_generatorTest` while witnessing
   `¬ IsEquivalenceEdge degenerateToTerminalEdge`.
3. **Combined conditional `#4991` classifier + chosen-lift transport summary & sharp negative control**:
   - `example_etaleRepresentability_classifier_and_transport_summary`: wires
     `coherentSliceClassifier_of_etaleArrows` + `#4991`'s `IsFullyFaithful (etaleSliceFunctor)`
     into `etaleRepresentability_classifier_and_transport_summary`, returning the slice
     equivalence, classifier comparison equivalence, global equivalence, pointwise equivalence,
     automatic sheafhood, and moving objectwise `Map_Y(V, f^* U)` fiber transport.
   - `isEmpty_markedArrowOver_degenerateToTerminal_of_terminalTarget` (**negative control**):
     proves `IsEmpty (MarkedArrowOver (lTopEdgeUnderlying degenerateToTerminalEdge) (Edge.id 1))`,
     showing concretely that for the non-invertible universal morphism `Deg ⟶ 1` (representing
     object `U = ∅`), no marked lift exists from `e_X = 1` — the étale slice `e_{X/∅} = Deg` is
     genuinely required.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom rightMappingSpace
   rightMappingSpace_kanComplex)
open HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.Examples.EtaleRepresentabilityTransport
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso sourceMap homEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.EtaleRepresentabilityAssembly

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Explicit prism collapse and unconditional `EtaleMarkedPrismData` / `EtaleMarkedCoherentPrismData` -/

/-- Order-preserving simplicial map `Δ[2] ⊗ Δ[1] ⟶ Δ[2]` sending `(i, 0) ↦ i` and `(i, 1) ↦ 2`. -/
private def prismCollapse : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := TypeCat.ofHom fun p ↦ stdSimplex.objMk ⟨fun j ↦
    if (stdSimplex.objEquiv p.2).toOrderHom j = 0 then (stdSimplex.objEquiv p.1).toOrderHom j
    else (2 : Fin 3), by
    intro a b hab
    have h1 : (stdSimplex.objEquiv p.1).toOrderHom a ≤ (stdSimplex.objEquiv p.1).toOrderHom b :=
      (stdSimplex.objEquiv p.1).toOrderHom.monotone hab
    have h2 : (stdSimplex.objEquiv p.2).toOrderHom a ≤ (stdSimplex.objEquiv p.2).toOrderHom b :=
      (stdSimplex.objEquiv p.2).toOrderHom.monotone hab
    by_cases hb : (stdSimplex.objEquiv p.2).toOrderHom b = 0
    · have ha : (stdSimplex.objEquiv p.2).toOrderHom a = 0 :=
        Fin.le_zero_iff.1 (h2.trans (le_of_eq hb))
      simp only [ha, hb, ↓reduceIte]
      exact h1
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact Fin.le_last _
      · exact le_rfl⟩
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    apply stdSimplex.ext
    intro j
    rfl

private theorem prismCollapse_left_ι₀ :
    SSet.ι₀ ≫ leftSquareInclusion ≫ prismCollapse.{u} = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem prismCollapse_left_ι₁ :
    SSet.ι₁ ≫ leftSquareInclusion ≫ prismCollapse.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem prismCollapse_left_top :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
        leftSquareInclusion ≫ prismCollapse.{u} =
      stdSimplex.δ (1 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j
  change (if (stdSimplex.objEquiv s).toOrderHom j = 0 then (0 : Fin 3) else 2) =
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom j)
  generalize (stdSimplex.objEquiv s).toOrderHom j = k
  fin_cases k <;> rfl

private theorem prismCollapse_left_bottom :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
        leftSquareInclusion ≫ prismCollapse.{u} =
      stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j
  change (if (stdSimplex.objEquiv s).toOrderHom j = 0 then (1 : Fin 3) else 2) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom j)
  generalize (stdSimplex.objEquiv s).toOrderHom j = k
  fin_cases k <;> rfl

private theorem prismCollapse_right_ι₀ :
    SSet.ι₀ ≫ rightSquareInclusion ≫ prismCollapse.{u} = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem prismCollapse_right_ι₁ :
    SSet.ι₁ ≫ rightSquareInclusion ≫ prismCollapse.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem prismCollapse_right_top :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
        rightSquareInclusion ≫ prismCollapse.{u} =
      stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j
  change (if (stdSimplex.objEquiv s).toOrderHom j = 0 then (1 : Fin 3) else 2) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom j)
  generalize (stdSimplex.objEquiv s).toOrderHom j = k
  fin_cases k <;> rfl

private theorem prismCollapse_right_bottom :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
        rightSquareInclusion ≫ prismCollapse.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j
  change (if (stdSimplex.objEquiv s).toOrderHom j = 0 then (2 : Fin 3) else 2) = 2
  split_ifs <;> rfl

private theorem prismCollapse_outer_ι₀ :
    SSet.ι₀ ≫ outerSquareInclusion ≫ prismCollapse.{u} = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem prismCollapse_outer_ι₁ :
    SSet.ι₁ ≫ outerSquareInclusion ≫ prismCollapse.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply stdSimplex.ext; intro j; rfl

private theorem ι₀_eq_lift :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply Prod.ext <;> apply stdSimplex.ext <;> intro j <;> rfl

private theorem ι₁_eq_lift :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply Prod.ext <;> apply stdSimplex.ext <;> intro j <;> rfl

private theorem spacesEdge_edge_eq_id_of_onePointSpace
    {x y : spaces.{u + 1} _⦋0⦌}
    (hx : x = spaces.ofKan onePointSpace.{u + 1})
    (hy : y = spaces.ofKan onePointSpace.{u + 1})
    (e : spaces.{u + 1}.Edge x y) : e.edge = (SSet.Edge.id y).edge := by
  subst hx hy
  have h : e = SSet.Edge.id (spaces.ofKan onePointSpace.{u + 1}) := by
    rw [← spacesEdgeOfHom_spacesHom e, ← spacesEdgeOfHom_spacesHom (SSet.Edge.id _)]
    congr 1
  exact congrArg SSet.Edge.edge h

private theorem isFinal_of_homotopyIso_local {C : SSet.{u + 2}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hy : IsFinal C y) (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    IsFinal C x :=
  (SimplicialMap.isHFinal_iff_isFinal x).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
      ((SimplicialMap.isHFinal_iff_isFinal y).2 hy))

private theorem isIso_homMk_of_isFinal_both {C : SSet.{u + 2}} [C.Quasicategory]
    {a b : C _⦋0⦌} (ha : IsFinal C a) (hb : IsFinal C b) (e : C.Edge a b) :
    IsIso (homMk e) := by
  obtain ⟨ta⟩ := ((SimplicialMap.isHFinal_iff_isFinal a).2 ha).isTerminal_homotopyCategory
  obtain ⟨tb⟩ := ((SimplicialMap.isHFinal_iff_isFinal b).2 hb).isTerminal_homotopyCategory
  have h := tb.hom_ext (homMk e) (ta.uniqueUpToIso tb).hom
  exact h ▸ Iso.isIso_hom (ta.uniqueUpToIso tb)

private theorem isEquivalenceEdge_of_isFinal_both {C : SSet.{u + 2}} [C.Quasicategory]
    {a b : C _⦋0⦌} (ha : IsFinal C a) (hb : IsFinal C b) (e : C.Edge a b) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
  change IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))))
  have key : ∀ {u₁ v₁ u₂ v₂ : C _⦋0⦌} (e₁ : C.Edge u₁ v₁) (e₂ : C.Edge u₂ v₂),
      e₁.edge = e₂.edge → IsIso (homMk e₂) → IsIso (homMk e₁) := by
    intro u₁ v₁ u₂ v₂ e₁ e₂ he h2
    obtain rfl : u₁ = u₂ := e₁.src_eq.symm.trans ((congrArg _ he).trans e₂.src_eq)
    obtain rfl : v₁ = v₂ := e₁.tgt_eq.symm.trans ((congrArg _ he).trans e₂.tgt_eq)
    rwa [SSet.Edge.ext he]
  exact key _ e (Equiv.apply_symm_apply _ _) (isIso_homMk_of_isFinal_both ha hb e)

private theorem isFinal_constFinalLTop_eval (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsFinal spaces.{u + 1}
      ((evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌)
        (edgeTgt constFinalLTopEdge.{u}).val) := by
  have hEq : (evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt constFinalLTopEdge.{u}).val =
      spaces.ofKan onePointSpace.{u + 1} := by
    have hTgt : edgeTgt constFinalLTopEdge.{u} = constFinalLTopSheaf.{u} := rfl
    rw [hTgt]
    exact eval_constFinalLTopSheaf v
  rw [hEq]
  exact isFinal_onePointSpace.{u + 1}

private theorem isFinal_constFinalFiber {tX : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (edgeTgt constFinalLTopEdge.{u}))}
    (d : EtaleFiberData.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u} tX η) :
    IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) d.fiber := by
  have hEquiv : IsEquivalenceEdge (SSet.ι₁ ≫ d.square) := by
    have hR : SSet.ι₁ ≫ d.square = SSet.yonedaEquiv.symm
        (lTopEdgeRestricted.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u}).edge := by
      rw [ι₁_eq_lift]; exact d.sides.right.symm
    rw [hR]
    have hId : (lTopEdgeRestricted.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u}).edge =
        (SSet.Edge.id ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
          constFinalLTopSheaf.{u})).edge := by
      dsimp only [lTopEdgeRestricted, constFinalLTopEdge]
      rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, SSet.const_comp]
      change (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
        (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op _
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦
        (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).map f.op _)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))))
    rw [Equiv.apply_symm_apply]
    have key : ∀ {a b c : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌}
        (e₁ : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge a b)
        (e₂ : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge c c),
        e₁.edge = e₂.edge → IsIso (homMk e₂) → IsIso (homMk e₁) := by
      intro a b c e₁ e₂ he h2
      obtain rfl : a = c := e₁.src_eq.symm.trans ((congrArg _ he).trans e₂.src_eq)
      obtain rfl : b = a := e₁.tgt_eq.symm.trans ((congrArg _ he).trans e₂.tgt_eq)
      rwa [SSet.Edge.ext he]
    exact key _ (SSet.Edge.id _) hId (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  have hProjEq : IsEquivalenceEdge (SSet.ι₀ ≫ d.square) :=
    (isPullbackSquare_iff_isEquivalenceEdge_ι₀ d.square hEquiv).1 d.isPullback
  have hL : SSet.ι₀ ≫ d.square = SSet.yonedaEquiv.symm d.proj.edge := by
    rw [ι₀_eq_lift]; exact d.sides.left.symm
  rw [hL] at hProjEq
  have hProjIso : IsIso (homMk d.proj) := by
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm d.proj.edge)))) at hProjEq
    have key : ∀ {a b c d' : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌}
        (e₁ : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge a b)
        (e₂ : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge c d'),
        e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
      intro a b c d' e₁ e₂ he h1
      obtain rfl : a = c := e₁.src_eq.symm.trans ((congrArg _ he).trans e₂.src_eq)
      obtain rfl : b = d' := e₁.tgt_eq.symm.trans ((congrArg _ he).trans e₂.tgt_eq)
      rwa [← SSet.Edge.ext he]
    exact key _ d.proj (Equiv.apply_symm_apply _ _) hProjEq
  exact isFinal_of_homotopyIso_local htX (asIso (homMk d.proj))

/-- Unconditional inhabitant of `EtaleMarkedPrismData` on `constFinalLTopEdge.{u}` (`1 ⟶ 1`) for
any `d : EtaleFiberData` and any `m : MarkedArrowOver`. -/
theorem nonempty_etaleMarkedPrismData_constFinal
    {tX : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (edgeTgt constFinalLTopEdge.{u}))}
    (d : EtaleFiberData.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u} tX η)
    (m : MarkedArrowOver (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u})
      (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u})) :
    Nonempty (EtaleMarkedPrismData.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u} d
      (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u}) m) := by
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  have hFinW : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) d.fiber :=
    isFinal_constFinalFiber htX d
  have : IsIso (homMk d.δX) := d.isIso_δX
  have hFinU : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      (smallToLargeSheavesObj.{u} spaces.{u} d.repObj) :=
    isFinal_of_homotopyIso_local hFinW (asIso (homMk d.δX))
  refine ⟨⟨fun v y ↦ ?_⟩⟩
  let Y := (catInfinity.vertexEquiv v.val).1
  let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
  have hY : IsInfinityTopos.{u, u + 1} Y := (mem_LTop_vertex_iff v.val).1 v.property
  let f : GeometricMorphism.{u, u + 1} Y spaces.{u} :=
    (hY.nonempty_geometricMorphism_to_spaces).some
  let L := (largeGeometricMorphism.{u} f).inverseImage
  have : IsIso (homMk (baseChangeRepEdge.{u} f d.repObj)) :=
    isIso_baseChangeRepEdge.{u} f d.repObj
  have hObjMk : ∀ x : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌,
      SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk x) = x :=
    fun x ↦ Equiv.apply_symm_apply SSet.HomotopyCategory.objEquiv x
  obtain ⟨δY_raw, hδY_raw⟩ := exists_edge_of_homotopyCategory_hom
    (inv (homMk (baseChangeRepEdge.{u} f d.repObj)) ≫ homMk (d.δX.map L))
  let δY : (largeSheaves.{u} Y : SSet.{u + 2}).Edge
      (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj))
      (L.app (op ⦋0⦌) d.fiber) :=
    SSet.Edge.mk δY_raw.edge (δY_raw.src_eq.trans (hObjMk _)) (δY_raw.tgt_eq.trans (hObjMk _))
  have hδY : homMk δY = inv (homMk (baseChangeRepEdge.{u} f d.repObj)) ≫ homMk (d.δX.map L) := by
    have hEq : δY = δY_raw := SSet.Edge.ext rfl
    exact (congrArg homMk hEq).trans hδY_raw
  have hMate : homMk (baseChangeRepEdge.{u} f d.repObj) ≫ homMk δY = homMk (d.δX.map L) := by
    rw [hδY, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  obtain ⟨V0, _⟩ := hY.exists_isFinal
  let V₁ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) _⦋0⦌ :=
    printedYonedaEvaluationVertex V0
  let evV := evalAtVertex V₁ spaces.{u + 1}
  let a0 := evV.app (op ⦋0⦌) ((largeSheaves.{u} Y).ι.app (op ⦋0⦌)
    (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)))
  let b0 := evV.app (op ⦋0⦌) ((largeSheaves.{u} Y).ι.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber))
  let t := (evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt constFinalLTopEdge.{u}).val
  have htEq : t = spaces.ofKan onePointSpace.{u + 1} := by
    have hTgt : edgeTgt constFinalLTopEdge.{u} = constFinalLTopSheaf.{u} := rfl
    change (evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeTgt constFinalLTopEdge.{u}).val = _
    rw [hTgt]
    exact eval_constFinalLTopSheaf v
  have ht : IsFinal spaces.{u + 1} t := isFinal_constFinalLTop_eval v
  have hFinLW : IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) (L.app (op ⦋0⦌) d.fiber) :=
    (largeGeometricMorphism.{u} f).leftExact.isFinal_image hFinW
  have hFinLU : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
      (L.app (op ⦋0⦌) (smallToLargeSheavesObj.{u} spaces.{u} d.repObj)) :=
    (largeGeometricMorphism.{u} f).leftExact.isFinal_image hFinU
  have hFinjY : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
      (smallToLargeSheavesObj.{u} Y (f.inverseImage.app (op ⦋0⦌) d.repObj)) :=
    isFinal_of_homotopyIso_local hFinLU (asIso (homMk (baseChangeRepEdge.{u} f d.repObj))).symm
  have ha0Fin : IsFinal spaces.{u + 1} a0 := isFinal_evalLargeSheaf.{u} Y V0 hFinjY
  have hb0Fin : IsFinal spaces.{u + 1} b0 := isFinal_evalLargeSheaf.{u} Y V0 hFinLW
  let eL : spaces.{u + 1}.Edge a0 b0 := (δY.map (largeSheaves.{u} Y).ι).map evV
  obtain ⟨fBt_s, h1, h0⟩ := ht.exists_hom b0
  let fBt : spaces.{u + 1}.Edge b0 t := SSet.Edge.mk fBt_s h1 h0
  have hObjMkSp : ∀ x : spaces.{u + 1} _⦋0⦌,
      SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk x) = x :=
    fun x ↦ Equiv.apply_symm_apply SSet.HomotopyCategory.objEquiv x
  obtain ⟨fAa_raw, hfAa_raw⟩ := exists_edge_of_homotopyCategory_hom (homMk eL ≫ homMk fBt)
  let fAa : spaces.{u + 1}.Edge a0 t :=
    SSet.Edge.mk fAa_raw.edge (fAa_raw.src_eq.trans (hObjMkSp _)) (fAa_raw.tgt_eq.trans (hObjMkSp _))
  have hfAa : homMk eL ≫ homMk fBt = homMk fAa := by
    have hEq : fAa = fAa_raw := SSet.Edge.ext rfl
    exact (hfAa_raw.symm).trans (congrArg homMk hEq.symm)
  have h2 : SSet.Truncated.HomotopyCategory₂.homMk eL.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk fBt.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk fAa.toTruncated := by
    have hMap := congrArg (homotopyCategoryIsoEdgeHomotopyCategory spaces.{u + 1}).hom.toFunctor.map hfAa
    simpa [Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map] using hMap
  let comp : SSet.Edge.CompStruct eL fBt fAa :=
    SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac h2)
  let κ : (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1} := SSet.yonedaEquiv.symm comp.simplex
  let σ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1} := prismCollapse.{u} ≫ κ
  have hκ2 : stdSimplex.δ (2 : Fin 3) ≫ κ = SSet.yonedaEquiv.symm eL.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, comp.d₂]
  have hκ0 : stdSimplex.δ (0 : Fin 3) ≫ κ = SSet.yonedaEquiv.symm fBt.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, comp.d₀]
  have hκ1 : stdSimplex.δ (1 : Fin 3) ≫ κ = SSet.yonedaEquiv.symm fAa.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, comp.d₁]
  have hκv2 : SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ κ =
      SSet.yonedaEquiv.symm (SSet.Edge.id t).edge := by
    apply SSet.yonedaEquiv.injective
    have hV2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
        (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]) ≫ κ = SSet.const t := by
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
          (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.ext; intro j; rfl
      rw [hconst, Category.assoc, Category.assoc, hκ0, fBt.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hV2, Equiv.apply_symm_apply]
    change spaces.{u + 1}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t =
      spaces.{u + 1}.map (SimplexCategory.σ (0 : Fin 1)).op t
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ spaces.{u + 1}.map f.op t)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
  have hSrcEq : (evalAtVertex v spaces.{u + 1}).app (op ⦋0⦌) (edgeSrc constFinalLTopEdge.{u}).val =
      spaces.ofKan onePointSpace.{u + 1} := by
    have hSrc : edgeSrc constFinalLTopEdge.{u} = constFinalLTopSheaf.{u} := rfl
    rw [hSrc]
    exact eval_constFinalLTopSheaf v
  have hM_edge : (m.hom.map (evalAtVertex v spaces.{u + 1})).edge = (SSet.Edge.id t).edge :=
    (spacesEdge_edge_eq_id_of_onePointSpace hSrcEq hSrcEq
      (m.hom.map (evalAtVertex v spaces.{u + 1}))).trans (by rw [hSrcEq, ← htEq])
  have hA_edge : ((lTopEdgeUnderlying.{u} constFinalLTopEdge.{u}).map
      (evalAtVertex v spaces.{u + 1})).edge = (SSet.Edge.id t).edge :=
    spacesEdge_edge_eq_id_of_onePointSpace hSrcEq htEq
      ((lTopEdgeUnderlying.{u} constFinalLTopEdge.{u}).map (evalAtVertex v spaces.{u + 1}))
  have hRpb : IsPullbackSquare (rightSquareInclusion ≫ σ) := by
    refine isPullbackSquare_of_isIso_horizontal (rightSquareInclusion ≫ σ) ?_ ?_
    · rw [show SSet.ι₀ ≫ rightSquareInclusion ≫ σ =
          (SSet.ι₀ ≫ rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, Category.assoc], prismCollapse_right_ι₀, hκ0]
      exact isEquivalenceEdge_of_isFinal_both hb0Fin ht fBt
    · rw [show SSet.ι₁ ≫ rightSquareInclusion ≫ σ =
          (SSet.ι₁ ≫ rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, Category.assoc], prismCollapse_right_ι₁, hκv2]
      exact isEquivalenceEdge_of_isFinal_both ht ht (SSet.Edge.id t)
  have hOpb : IsPullbackSquare (outerSquareInclusion ≫ σ) := by
    refine isPullbackSquare_of_isIso_horizontal (outerSquareInclusion ≫ σ) ?_ ?_
    · rw [show SSet.ι₀ ≫ outerSquareInclusion ≫ σ =
          (SSet.ι₀ ≫ outerSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, Category.assoc], prismCollapse_outer_ι₀, hκ1]
      exact isEquivalenceEdge_of_isFinal_both ha0Fin ht fAa
    · rw [show SSet.ι₁ ≫ outerSquareInclusion ≫ σ =
          (SSet.ι₁ ≫ outerSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, Category.assoc], prismCollapse_outer_ι₁, hκv2]
      exact isEquivalenceEdge_of_isFinal_both ht ht (SSet.Edge.id t)
  have hLsides : IsSquareWithSides (leftSquareInclusion ≫ σ)
      eL fAa fBt (m.hom.map (evalAtVertex v spaces.{u + 1})) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          leftSquareInclusion ≫ σ = (SSet.ι₀ ≫ leftSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        rw [← ι₀_eq_lift]; simp only [σ, Category.assoc], prismCollapse_left_ι₀, hκ2]
    · rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          leftSquareInclusion ≫ σ =
          (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
            leftSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, LeanFormalizations.Quasicategories.leftCylinderEndpoint, Category.assoc],
        prismCollapse_left_top, hκ1]
    · rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          leftSquareInclusion ≫ σ =
          (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
            leftSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, LeanFormalizations.Quasicategories.leftCylinderEndpoint, Category.assoc],
        prismCollapse_left_bottom, hκ0]
    · rw [show lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
          leftSquareInclusion ≫ σ = (SSet.ι₁ ≫ leftSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        rw [← ι₁_eq_lift]; simp only [σ, Category.assoc], prismCollapse_left_ι₁, hκv2, hM_edge]
  have hRsides : IsSquareWithSides (rightSquareInclusion ≫ σ)
      fBt fBt (SSet.Edge.id t)
      ((lTopEdgeUnderlying.{u} constFinalLTopEdge.{u}).map (evalAtVertex v spaces.{u + 1})) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          rightSquareInclusion ≫ σ = (SSet.ι₀ ≫ rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        rw [← ι₀_eq_lift]; simp only [σ, Category.assoc], prismCollapse_right_ι₀, hκ0]
    · rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          rightSquareInclusion ≫ σ =
          (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
            rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, LeanFormalizations.Quasicategories.leftCylinderEndpoint, Category.assoc],
        prismCollapse_right_top, hκ0]
    · rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          rightSquareInclusion ≫ σ =
          (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
            rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        simp only [σ, LeanFormalizations.Quasicategories.leftCylinderEndpoint, Category.assoc],
        prismCollapse_right_bottom, hκv2]
    · rw [show lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
          rightSquareInclusion ≫ σ = (SSet.ι₁ ≫ rightSquareInclusion ≫ prismCollapse.{u}) ≫ κ by
        rw [← ι₁_eq_lift]; simp only [σ, Category.assoc], prismCollapse_right_ι₁, hκv2, hA_edge]
  have hy : ∀ pt, mapπ₀ (spacesHom (SSet.Edge.id t)).hom pt = π₀.mk y := by
    intro pt
    have hSub : Subsingleton ((spaces.vertexEquiv t).obj _⦋0⦌) := by
      rw [htEq, spaces.vertexEquiv_ofKan]; change Subsingleton PUnit.{u + 2}; infer_instance
    obtain ⟨p, rfl⟩ := π₀.mk_surjective pt
    exact congrArg π₀.mk (Subsingleton.elim _ y)
  exact ⟨f, δY, V₁, t, ht, σ, fBt, fAa, fBt, SSet.Edge.id t,
    hMate, hRpb, hOpb, hLsides, hRsides, hy⟩

/-- Unconditional inhabitant of `EtaleMarkedCoherentPrismData` on `constFinalLTopEdge.{u}` (`1 ⟶ 1`),
exercising Unit A's `isIso_of_coherentPullbackComparison` via the transported pullback square. -/
theorem nonempty_etaleMarkedCoherentPrismData_constFinal
    {tX : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (edgeTgt constFinalLTopEdge.{u}))}
    (d : EtaleFiberData.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u} tX η)
    (m : MarkedArrowOver (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u})
      (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u})) :
    Nonempty (EtaleMarkedCoherentPrismData.{u} constFinalLTopEdge.{u} isInfinityTopos_spaces.{u} d
      (lTopEdgeUnderlying.{u} constFinalLTopEdge.{u}) m) := by
  obtain ⟨P⟩ := nonempty_etaleMarkedPrismData_constFinal htX d m
  refine ⟨⟨fun v y ↦ ?_⟩⟩
  let Y := (catInfinity.vertexEquiv v.val).1
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  let : Y.Quasicategory := (catInfinity.vertexEquiv v.val).2
  let C : SSet.{u + 2} := largeSheaves.{u} Y
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨f, δY, V₁, t, ht, σ, fBt, fAa, fBb, tc,
    hMate, hRpb, hOpb, hLsides, hRsides, hy⟩ := P.atPoint v y
  let L := (largeGeometricMorphism.{u} f).inverseImage
  obtain ⟨tr⟩ := d.transport (isUniversalLTopSheafMorphism_const constFinalLTopSheaf.{u}) f htX
  obtain ⟨v₀, v₁, F_arrow, hF, h₀, -, -, -⟩ :=
    exists_edge_of_square tr.sidesY.left tr.sidesY.top tr.sidesY.bottom tr.sidesY.right
  have hFCart : IsCartesianHom (arrowEndpoint C 1) (homMk F_arrow) := by
    rw [isCartesianHom_homMk_iff, hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact tr.isPullbackY
  have hSrc : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = L.app (op ⦋0⦌) d.fiber :=
    (arrowVertexEdge v₀).src_eq.symm.trans ((congrArg (C.δ 1) h₀.symm).trans (d.proj.map L).src_eq)
  refine ⟨f, L.app (op ⦋0⦌) d.fiber, SSet.Edge.id (L.app (op ⦋0⦌) d.fiber), δY,
    v₀, v₁, v₀, v₁, homMk F_arrow, homMk F_arrow, 𝟙 _, 𝟙 _, hSrc, hSrc,
    V₁, t, ht, σ, fBt, fAa, fBb, tc,
    hFCart, hFCart, by simp, inferInstance, by simp; infer_instance,
    by
      rw [SSet.HomotopyCategory.homMk_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      exact (SSet.mapHomotopyCategory (arrowEndpoint C 0)).map_id _,
    by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]; exact hMate,
    hRpb, hOpb, hLsides, hRsides, hy⟩

/-- **Chosen-lift assembled positive moving witness (partial HTT Lemma 6.3.5.25).**
Unconditionally executes the post-`U` chosen-lift endpoint
`exists_etaleRepresentability_of_chosenLift`, the chosen-lift coherent-cospan endpoint
`isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData`,
`exists_etaleFiberData_of_point`, and moving fiber transport along
`sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`.
(Note: because `constFinalLTopEdge` has contractible fiber, every marked lift over `1` is
already an equivalence; for non-trivial fibers such as a two-point object `U` in spaces, only
the tautological generator lift is expected to carry a prism.) -/
theorem example_assembled_etaleRepresentability_constFinal :
    let α := constFinalLTopEdge.{u}
    let f := sliceToSpacesGeometricMorphism.{u}
    let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
    let : spacesOverBool.{u}.Quasicategory := isInfinityTopos_spacesOverBool.{u}.quasicategory
    ∃ (tX : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌)
      (η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge tX
        ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)))
      (d : EtaleFiberData.{u} α isInfinityTopos_spaces.{u} tX η)
      (H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌)
      (gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val)
      (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ),
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ V : spacesOverBool.{u} _⦋0⦌,
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evalLargeSheaf.{u} spacesOverBool.{u} V) ∧
          Nonempty (SSet.HomotopyCategory.mk
              ((evalLargeSheaf.{u} spacesOverBool.{u} V).app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  let α := constFinalLTopEdge.{u}
  let f := sliceToSpacesGeometricMorphism.{u}
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  let : spacesOverBool.{u}.Quasicategory := isInfinityTopos_spacesOverBool.{u}.quasicategory
  have hUniv : IsUniversalLTopSheafMorphism.{u} α :=
    isUniversalLTopSheafMorphism_const constFinalLTopSheaf.{u}
  have hSmall : HasEssentiallySmallFibersOnLTop.{u} α :=
    hasEssentiallySmallFibersOnLTop_constFinal.{u}
  let tPt : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
  have htPt : IsFinal spaces.{u} tPt := isFinal_onePointSpace.{u}
  have hEvEq : (evalLargeSheaf.{u} spaces.{u} tPt).app (op ⦋0⦌)
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)) =
      spaces.ofKan onePointSpace.{u + 1} := by
    have hComp := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (lTopSheafRestriction_comp_evalLargeSheaf.{u} isInfinityTopos_spaces.{u} tPt) (op ⦋0⦌))
      (edgeTgt α)
    change (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u} ≫
        evalLargeSheaf.{u} spaces.{u} tPt).app (op ⦋0⦌) (edgeTgt α) = _
    rw [hComp]
    exact eval_constFinalLTopSheaf
      ((etaleSliceFunctor isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (etaleSliceVertex tPt))
  let xPt : (spaces.vertexEquiv ((evalLargeSheaf.{u} spaces.{u} tPt).app (op ⦋0⦌)
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)))).obj _⦋0⦌ :=
    cast (by rw [hEvEq, spaces.vertexEquiv_ofKan]; rfl) PUnit.unit
  obtain ⟨η, hFin, -⟩ := exists_etaleFiberData_of_point.{u} hSmall isInfinityTopos_spaces.{u} htPt xPt
  have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hLift : ∃ β : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge
      (edgeSrc α).val (edgeSrc α).val,
      homMk β ≫ homMk (lTopEdgeUnderlying.{u} α) = homMk (lTopEdgeUnderlying.{u} α) :=
    ⟨SSet.Edge.id (edgeSrc α).val, by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]⟩
  obtain ⟨m₀⟩ := exists_markedYoneda_lift (lTopEdgeUnderlying.{u} α) (lTopEdgeUnderlying.{u} α) hLift
  obtain ⟨d, H, gρ, m, hEq, -, hSheaf, hHom, hTrans⟩ :=
    exists_etaleRepresentability_of_chosenLift hUniv hSmall
      isInfinityTopos_spaces.{u} hFin η
      (fun d' ↦ ⟨(edgeSrc α).val, lTopEdgeUnderlying.{u} α, m₀,
        nonempty_etaleMarkedPrismData_constFinal hFin d' m₀⟩)
  -- Also exercise the coherent-cospan prism theorem on the same `(d, m₀)`:
  obtain ⟨Pcoh⟩ := nonempty_etaleMarkedCoherentPrismData_constFinal hFin d m₀
  have _ := isEquivalenceEdge_and_isLTopSheaf_of_etaleMarkedCoherentPrismData
    hUniv isInfinityTopos_spaces.{u} hFin d Pcoh
  refine ⟨smallToLargeSheavesObj.{u} spaces.{u} tPt, η, d, H, gρ, m, hEq, hSheaf, hHom, fun V ↦ ?_⟩
  obtain ⟨tr, hPb, -, hIso⟩ := hTrans f V
  exact ⟨tr, hPb, hIso⟩

/-! ### Part 2: Non-invertible universal sheaf morphism `degenerateToTerminalEdge : Deg ⟶ 1` -/

/-- **Non-invertible moving-sections assembly control.** Exercises `exists_etaleFiberData`,
`EtaleFiberData.transport` along the moving geometric morphism `emptySliceToSpaces : spaces_{/∅} ⟶ spaces`,
`EtaleTransportData.objectwiseFiberIso`, `EtaleTransportData.directImageEval_edge`,
`EtaleTransportData.exists_commonCospanComparison`, and `EtaleTransportData.tautological_generatorTest`
on the NON-INVERTIBLE universal sheaf morphism `degenerateToTerminalEdge : Deg ⟶ 1`. -/
theorem example_assembled_degenerate_nonInvertible_transport :
    let f := emptySliceToSpaces.{u}
    let α := degenerateToTerminalEdge.{u}
    let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
    let : spacesOverEmpty.{u}.Quasicategory := isInfinityTopos_spacesOverEmpty.{u}.quasicategory
    ¬ IsEquivalenceEdge α ∧
    ∃ (η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge (terminalLargeSheaf.{u} spaces.{u})
        ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)))
      (d : EtaleFiberData.{u} α isInfinityTopos_spaces.{u} (terminalLargeSheaf.{u} spaces.{u}) η)
      (tr : EtaleTransportData.{u} α f d),
      (∀ V : spacesOverEmpty.{u} _⦋0⦌,
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        IsPullbackSquare (tr.squareY ≫ evalLargeSheaf.{u} spacesOverEmpty.{u} V) ∧
        Nonempty (SSet.HomotopyCategory.mk
            ((evalLargeSheaf.{u} spacesOverEmpty.{u} V).app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
          SSet.HomotopyCategory.mk
            (spaces.ofKan
              (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) ∧
      ∃ γW : (largeSheaves.{u} spacesOverEmpty.{u} : SSet.{u + 2}).Edge
          (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber)
          (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) d.fiber),
        IsIso (homMk γW) := by
  let f := emptySliceToSpaces.{u}
  let α := degenerateToTerminalEdge.{u}
  have htFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      (terminalLargeSheaf.{u} spaces.{u}) :=
    isFinal_terminalLargeSheaf.{u} spaces.{u}
  have hGFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)) := by
    rw [edgeTgt_degenerateToTerminalEdge]
    exact isFinal_constFinalRestriction isInfinityTopos_spaces.{u}
  obtain ⟨ηe, hη1, hη0⟩ := hGFin.exists_hom (terminalLargeSheaf.{u} spaces.{u})
  let η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge (terminalLargeSheaf.{u} spaces.{u})
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)) :=
    SSet.Edge.mk ηe hη1 hη0
  obtain ⟨d⟩ := exists_etaleFiberData.{u}
    hasEssentiallySmallFibersOnLTop_degenerateToTerminal.{u} isInfinityTopos_spaces.{u} htFin η
  obtain ⟨tr⟩ := d.transport isUniversalLTopSheafMorphism_degenerateToTerminal.{u} f htFin
  have _ := tr.directImageEval_edge (edgeSrc α)
  have _ := tr.tautological_generatorTest (edgeSrc α) (homMk d.topEdge)
  obtain ⟨γW, hγW, -, -⟩ := tr.exists_commonCospanComparison tr.isPullbackY tr.sidesY
  refine ⟨not_isEquivalenceEdge_degenerateToTerminal.{u}, η, d, tr, fun V ↦ ?_, γW, hγW⟩
  have hV := tr.objectwiseFiberIso V
  exact ⟨hV.1, hV.2.2⟩

/-! ### Part 3: Combined `#4991` classifier + transport summary and negative control -/

/-- Wires `coherentSliceClassifier_of_etaleArrows` + `#4991`'s `IsFullyFaithful (etaleSliceFunctor)`
together with our unconditional `EtaleMarkedPrismData` into
`etaleRepresentability_classifier_and_transport_summary`, extracting the slice equivalence,
classifier equivalence, global equivalence, automatic sheafhood, and moving objectwise
`Map_Y(V, f^* U)` fiber transport along `sliceToSpacesGeometricMorphism`. -/
theorem example_etaleRepresentability_classifier_and_transport_summary
    (hE : IsCocartesianFibration lTopEtaleArrowsSource.{u})
    (hFF : SimplicialMap.IsFullyFaithful
      (EtaleSliceFunctor.etaleSliceFunctor isInfinityTopos_spaces.{u})) :
    let α := constFinalLTopEdge.{u}
    let f := sliceToSpacesGeometricMorphism.{u}
    let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
    let : spacesOverBool.{u}.Quasicategory := isInfinityTopos_spacesOverBool.{u}.quasicategory
    ∃ (tX : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌)
      (η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge tX
        ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)))
      (d : EtaleFiberData.{u} α isInfinityTopos_spaces.{u} tX η)
      (m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) (lTopEdgeUnderlying.{u} α)),
      IsIso (homMk d.δX) ∧
      SSet.categoricalEquivalences
        (EtaleSliceFunctor.etaleSliceFunctor isInfinityTopos_spaces.{u}) ∧
      SSet.categoricalEquivalences (coherentSliceClassifier_of_etaleArrows.{u} hE).comparison ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ V : spacesOverBool.{u} _⦋0⦌,
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evalLargeSheaf.{u} spacesOverBool.{u} V) ∧
          Nonempty (SSet.HomotopyCategory.mk
              ((evalLargeSheaf.{u} spacesOverBool.{u} V).app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  let α := constFinalLTopEdge.{u}
  let f := sliceToSpacesGeometricMorphism.{u}
  have htFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      (terminalLargeSheaf.{u} spaces.{u}) :=
    isFinal_terminalLargeSheaf.{u} spaces.{u}
  have hGFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)) :=
    isFinal_constFinalRestriction isInfinityTopos_spaces.{u}
  obtain ⟨ηe, hη1, hη0⟩ := hGFin.exists_hom (terminalLargeSheaf.{u} spaces.{u})
  let η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge (terminalLargeSheaf.{u} spaces.{u})
      ((lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}).app (op ⦋0⦌) (edgeTgt α)) :=
    SSet.Edge.mk ηe hη1 hη0
  obtain ⟨d⟩ := exists_etaleFiberData.{u}
    hasEssentiallySmallFibersOnLTop_constFinal.{u} isInfinityTopos_spaces.{u} htFin η
  have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨m⟩ := exists_markedYoneda_lift (lTopEdgeUnderlying.{u} α) (lTopEdgeUnderlying.{u} α)
    ⟨SSet.Edge.id _, by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]⟩
  obtain ⟨P⟩ := nonempty_etaleMarkedPrismData_constFinal htFin d m
  obtain ⟨hSlice, hCmp, hEq, -, hSheaf, -, hTrans⟩ :=
    etaleRepresentability_classifier_and_transport_summary
      (coherentSliceClassifier_of_etaleArrows.{u} hE) hE
      (isUniversalLTopSheafMorphism_const constFinalLTopSheaf.{u})
      isInfinityTopos_spaces.{u} hFF htFin d P
  refine ⟨terminalLargeSheaf.{u} spaces.{u}, η, d, m, d.isIso_δX, hSlice, hCmp, hEq, hSheaf,
    fun V ↦ ?_⟩
  obtain ⟨tr, hPb, -, hIso⟩ := hTrans f V
  exact ⟨tr, hPb, hIso⟩

/-- **Sharp negative control**: for the non-invertible universal sheaf morphism
`degenerateToTerminalEdge : Deg ⟶ 1` (whose fiber over `spaces.{u}` is represented by the empty
object `U = ∅`), there is NO marked lift `MarkedArrowOver` out of `H = 1 = e_{spaces}`.
Evaluating any morphism `1 ⟶ Deg` at `spaces.{u}` would map the point `onePointSpace` into
`emptySpace`, which is impossible; replacing `e_X = 1` by the étale slice `e_{X/U} = e_{spaces/∅} = Deg`
is genuinely required. -/
theorem isEmpty_markedArrowOver_degenerateToTerminal_of_terminalTarget :
    IsEmpty (MarkedArrowOver
      (lTopEdgeUnderlying.{u} degenerateToTerminalEdge.{u})
      (SSet.Edge.id (edgeTgt degenerateToTerminalEdge.{u}).val)) := by
  refine ⟨fun m ↦ ?_⟩
  let e : spaces.{u + 1}.Edge
      ((evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
        (edgeTgt degenerateToTerminalEdge.{u}).val)
      ((evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
        (edgeSrc degenerateToTerminalEdge.{u}).val) :=
    m.hom.map (evalAtVertex spacesLTopVertex.{u} spaces.{u + 1})
  have hTgt : (evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
      (edgeTgt degenerateToTerminalEdge.{u}).val = spaces.ofKan onePointSpace.{u + 1} := by
    rw [edgeTgt_degenerateToTerminalEdge]
    exact eval_constFinalLTopSheaf spacesLTopVertex.{u}
  have hSrc : (evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
      (edgeSrc degenerateToTerminalEdge.{u}).val = spaces.ofKan presheaves.emptySpace.{u + 1} := by
    rw [edgeSrc_degenerateToTerminalEdge]
    exact (eval_degenerateLocusSheaf spacesLTopVertex.{u}).trans degenerateLocusFunctor_at_spaces.{u}
  let g := spacesHom e
  have hPt : (spaces.vertexEquiv _).obj _⦋0⦌ :=
    g.hom.app (op ⦋0⦌) (cast (by rw [hTgt, spaces.vertexEquiv_ofKan]; rfl) PUnit.unit)
  rw [hSrc, spaces.vertexEquiv_ofKan] at hPt
  exact PEmpty.elim hPt

end

end HigherToposTheory.Examples.EtaleRepresentabilityAssembly
