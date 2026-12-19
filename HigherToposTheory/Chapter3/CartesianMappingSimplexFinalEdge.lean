module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
public import HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
import HigherToposTheory.Chapter2.CoherentNerveEdge
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# The last edge of the Cartesian mapping simplex

[HTT Lemma 3.2.2.9, April 2017, printed pp. 182–183](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=200)
describes postcomposition by the actual last marked edge. Reversing the simplex
and its coherent realization identifies this map with precomposition by the
first marked edge in the covariant model.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory BraidedCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift toUnit)
open LeanFormalizations.Quasicategories RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianMappingSimplexFinalEdge

open CovariantMappingSimplexMixedHoms

noncomputable section

local notation "R" => coherentRealization
local notation "V" => coherentRealizationVerticesIso
local notation "C[" X "]" => coherentRealization.obj X
local notation "ℌ" => realizedHom coherentRealization coherentRealizationVerticesIso
local notation "v" => vertex coherentRealization coherentRealizationVerticesIso

/-- The penultimate ordinal label in the base of the positive-dimensional mapping simplex. -/
abbrev penultimate (n : ℕ) : Fin (n + 2) := (1 : Fin (n + 2)).rev

theorem penultimate_val (n : ℕ) : (penultimate n).val = n := by
  rw [penultimate, Fin.val_rev, Fin.val_one]
  omega

/-- The last edge of the standard simplex, with endpoints `n` and `n + 1`. -/
abbrev finalBaseEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe (penultimate n) (Fin.last (n + 1)) (Fin.le_last _)

theorem finalBaseEdge_rev (n : ℕ) : SimplexCategory.rev.map (finalBaseEdge n) = initialBaseEdge n := by
  refine SimplexCategory.Hom.ext_one_left _ _ ?_ ?_
  · rw [SimplexCategory.rev_map_apply]
    exact Fin.rev_last _
  · rw [SimplexCategory.rev_map_apply]
    exact Fin.rev_rev _

/-- A vertex in a specified fiber of the last-vertex model. -/
abbrev fiberVertex {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (i : Fin (n + 2)) (y : (D.obj (op i)) _⦋0⦌) : (cartesianMappingSimplex D) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i, y⟩

/-- The actual last edge with degenerate coordinate at the given final-fiber vertex. -/
abbrev markedFinalEdge {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D :=
  SSet.yonedaEquiv.symm
    (⟨finalBaseEdge n, (D.obj (op (Fin.last (n + 1)))).σ 0 y⟩ : (cartesianMappingSimplex D) _⦋1⦌)

theorem markedFinalEdge_projection {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    markedFinalEdge D y ≫ cartesianMappingSimplexProjection D = stdSimplex.map (finalBaseEdge n) := by
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, markedFinalEdge, Equiv.apply_symm_apply]

theorem markedFinalEdge_mem_marked {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    markedFinalEdge D y ∈ cartesianMappingSimplexMarkedEdges D :=
  (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D (finalBaseEdge n) _).2
    ((D.obj _).σ_mem_degenerate 0 y)

/-- The original diagram transition from the final fiber to its predecessor. -/
abbrev finalTransition {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) :
    D.obj (op (Fin.last (n + 1))) ⟶ D.obj (op (penultimate n)) :=
  D.map (homOfLE (Fin.le_last (penultimate n))).op

private theorem markedFinalEdge_endpoint_coord {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) (i : Fin 2) :
    edgeVertex (markedFinalEdge D y) i =
      (cartesianMappingSimplex D).map (SimplexCategory.δ i.rev).op
        (⟨finalBaseEdge n, (D.obj (op (Fin.last (n + 1)))).σ 0 y⟩ : (cartesianMappingSimplex D) _⦋1⦌) := by
  have hv : SSet.yonedaEquiv (stdSimplex.δ (i.rev)) = intervalVertex.{u} i := by
    fin_cases i
    · exact (congrArg SSet.yonedaEquiv stdSimplex.δ_one_eq_const).trans (SSet.yonedaEquiv_const _)
    · exact (congrArg SSet.yonedaEquiv stdSimplex.δ_zero_eq_const).trans (SSet.yonedaEquiv_const _)
  change (markedFinalEdge D y).app (op ⦋0⦌) (intervalVertex i) = _
  erw [← hv, ← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
    markedFinalEdge, Equiv.apply_symm_apply]

theorem markedFinalEdge_source {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    edgeVertex (markedFinalEdge D y) 0 =
      fiberVertex D (penultimate n) ((finalTransition D).app (op ⦋0⦌) y) := by
  rw [markedFinalEdge_endpoint_coord]
  refine Sigma.ext ?_ ?_
  · apply SimplexCategory.Hom.ext_zero_left
    rfl
  · exact heq_of_eq (congrArg ((finalTransition D).app (op ⦋0⦌))
      ((D.obj (op (Fin.last (n + 1)))).δ_comp_σ_succ_apply (0 : Fin 1) y))

theorem markedFinalEdge_target {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    edgeVertex (markedFinalEdge D y) 1 = fiberVertex D (Fin.last (n + 1)) y := by
  rw [markedFinalEdge_endpoint_coord]
  refine Sigma.ext ?_ ?_
  · apply SimplexCategory.Hom.ext_zero_left
    rfl
  · have hId : cartesianMappingSimplexLastVertexMap (SimplexCategory.δ (0 : Fin 2)).op
        (finalBaseEdge n) = 𝟙 _ := Subsingleton.elim _ _
    change HEq ((D.map (cartesianMappingSimplexLastVertexMap (SimplexCategory.δ (0 : Fin 2)).op
      (finalBaseEdge n))).app _ ((D.obj _).δ (0 : Fin 2) ((D.obj _).σ 0 y))) y
    erw [hId, D.map_id, SSet.δ_comp_σ_self_apply (i := (0 : Fin 1))]
    rfl

/-- The original simplicial map given by postcomposition with a realized edge. -/
def edgePostcomp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    ℌ x (edgeVertex e 0) ⟶ ℌ x (edgeVertex e 1) :=
  (ρ_ _).inv ≫ (_ ◁ realizedEdge e) ≫ eComp SSet.{u} _ _ _

/-- The postcomposition map is the literal enriched composite with the realized edge. -/
theorem edgePostcomp_eq {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    edgePostcomp e x = (ρ_ _).inv ≫ (_ ◁ realizedEdge e) ≫ eComp SSet.{u} _ _ _ := by
  unfold edgePostcomp
  rfl

open NativeCoherentOpposite

private abbrev realizeOpposite (X : SSet.{u}) : C[X.op] ⟶ NativeCoherentOpposite.O (C[X]) :=
  coherentRealizationOpIso.hom.app X

private def realizeStandardOpposite (d : SimplexCategory) :
    C[(stdSimplex.{u}.obj d)] ⟶ NativeCoherentOpposite.O (C[(stdSimplex.{u}.obj d)]) :=
  (R).map (stdSimplex.opIso d).inv ≫ realizeOpposite _

private theorem realizeOpposite_naturality {X : SSet.{u}} {d : SimplexCategory}
    (f : (stdSimplex.{u}.obj d) ⟶ X) :
    (R).map ((stdSimplex.opIso d).inv ≫ SSet.opFunctor.map f) ≫ realizeOpposite X =
      realizeStandardOpposite d ≫ enrichedOp.map ((R).map f) := by
  have h := coherentRealizationOpIso.hom.naturality f
  change (R).map (SSet.opFunctor.map f) ≫ realizeOpposite X =
    realizeOpposite _ ≫ enrichedOp.map ((R).map f) at h
  erw [Functor.map_comp, Category.assoc, h]
  exact (Category.assoc _ _ _).symm

private theorem realizationPoint_subsingleton : Subsingleton C[(Δ[0] : SSet.{u})] := by
  let T := (V).hom.app (Δ[0] : SSet.{u})
  have hT : Function.Injective T := (mono_iff_injective T).1 inferInstance
  exact ⟨fun x y ↦ hT (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))⟩

private theorem const_app_vertex {X : SSet.{u}} (x : X _⦋0⦌) (pt : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const x).app (op ⦋0⦌) pt = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  rw [h, op_id]
  exact ConcreteCategory.congr_hom (X.map_id _) x

/-- The native realization comparison sends a vertex to its opposite with the same label. -/
theorem realizeOpposite_vertex {X : SSet.{u}} (x : X.op _⦋0⦌) :
    (coherentRealizationOpIso.hom.app X).obj (v x) = op (v (SSet.opObjEquiv x)) := by
  let x' := SSet.opObjEquiv x
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x'
  have h := realizeOpposite_naturality f
  have hf : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map f = SSet.const x := by
    change _ ≫ SSet.opFunctor.map (SSet.const x') = _
    rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    exact congrArg SSet.const (SSet.opObjEquiv.symm_apply_apply x)
  change (realizeOpposite X).obj (v x) = _
  have hc : ((R).map (SSet.const x : Δ[0] ⟶ X.op)).obj (v pt) = v x :=
    (vertex_map R V (SSet.const x) pt).trans (congrArg (vertex R V) (const_app_vertex x pt))
  have hobj := congrArg (fun g : C[(Δ[0] : SSet.{u})] ⟶ NativeCoherentOpposite.O (C[X]) ↦
    g.obj (v pt)) h
  erw [hf] at hobj
  change (realizeOpposite X).obj (((R).map (SSet.const x : Δ[0] ⟶ X.op)).obj (v pt)) =
    (enrichedOp.map ((R).map f)).obj ((realizeStandardOpposite ⦋0⦌).obj (v pt)) at hobj
  have hi : (realizeStandardOpposite.{u} ⦋0⦌).obj (v pt) = op (v pt) := by
    apply Opposite.unop_injective
    exact realizationPoint_subsingleton.elim _ _
  have hEnd := (vertex_map R V f pt).trans (congrArg (vertex R V) (const_app_vertex x' pt))
  exact (congrArg (realizeOpposite X).obj hc.symm).trans (hobj.trans
    ((congrArg (enrichedOp.map ((R).map f)).obj hi).trans (congrArg op hEnd)))

private theorem realizeStandardOpposite_intervalVertex (i : Fin 2) :
    (realizeStandardOpposite.{u} ⦋1⦌).obj (v (intervalVertex i)) = op (v (intervalVertex i.rev)) := by
  change (realizeOpposite (Δ[1] : SSet.{u})).obj
    (((R).map (stdSimplex.opIso ⦋1⦌).inv).obj (v (intervalVertex i))) = _
  rw [vertex_map, realizeOpposite_vertex]
  congr 2

private def intervalHom_isTerminal : IsTerminal (ℌ (intervalVertex.{u} 0) (intervalVertex 1)) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  let f := homMap e.hom (interval_realizedVertex 0) (interval_realizedVertex 1)
  let := CoherentWeight.isIso_homMap_iso e (interval_realizedVertex 0) (interval_realizedVertex 1)
  exact CartesianMonoidalCategory.isTerminalTensorUnit.ofIso
    (coherentIntervalPathIso ≪≫ (asIso f).symm)

private theorem opEdgeMap_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    opEdgeMap (MarkedSSet.unopEdge e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [opEdgeMap, yonedaEquiv_opEdgeMap, MarkedSSet.yonedaEquiv_unopEdge, Equiv.symm_apply_apply]

private theorem realizedOppositeEdge_functor {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    (R).map e ≫ realizeOpposite X =
      realizeStandardOpposite ⦋1⦌ ≫ enrichedOp.map ((R).map (MarkedSSet.unopEdge e)) := by
  have h := realizeOpposite_naturality (MarkedSSet.unopEdge e)
  change (R).map (opEdgeMap (MarkedSSet.unopEdge e)) ≫ realizeOpposite X = _ at h
  rwa [opEdgeMap_unopEdge] at h

theorem realizeOpposite_edgeVertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) (i : Fin 2) :
    (coherentRealizationOpIso.hom.app X).obj (v (edgeVertex e i)) =
      op (v (edgeVertex (MarkedSSet.unopEdge e) i.rev)) := by
  change (realizeOpposite X).obj (v (e.app _ (intervalVertex i))) = _
  rw [← vertex_map R V e (intervalVertex i)]
  change (((R).map e ≫ realizeOpposite X)).obj (v (intervalVertex i)) = _
  rw [realizedOppositeEdge_functor]
  change (enrichedOp.map ((R).map (MarkedSSet.unopEdge e))).obj
    ((realizeStandardOpposite ⦋1⦌).obj (v (intervalVertex i))) = _
  rw [realizeStandardOpposite_intervalVertex]
  exact congrArg op (vertex_map R V (MarkedSSet.unopEdge e) (intervalVertex i.rev))

/-- Realizing the original edge and then reversing its endpoints carries its Hom
point to the point determined by the reversed simplicial edge. -/
theorem realizeOpposite_realizedEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    realizedEdge e ≫ homMap (coherentRealizationOpIso.hom.app X)
      (realizeOpposite_edgeVertex e 0) (realizeOpposite_edgeVertex e 1) =
      realizedEdge (MarkedSSet.unopEdge e) := by
  let e' := MarkedSSet.unopEdge e
  let h₀ := realizeStandardOpposite_intervalVertex.{u} 0
  let h₁ := realizeStandardOpposite_intervalVertex.{u} 1
  have hp : intervalPoint.{u} ≫ homMap (realizeStandardOpposite ⦋1⦌) h₀ h₁ = intervalPoint :=
    intervalHom_isTerminal.hom_ext _ _
  have he (i : Fin 2) : (((R).map e) ≫ realizeOpposite X).obj (v (intervalVertex i)) =
      op (v (edgeVertex e' i.rev)) :=
    (congrArg (realizeOpposite X).obj (vertex_map R V e (intervalVertex i))).trans
      (realizeOpposite_edgeVertex e i)
  have h := homMap_comp (H := (R).map e ≫ realizeOpposite X) rfl
    (vertex_map R V e (intervalVertex 0)) (vertex_map R V e (intervalVertex 1))
    (realizeOpposite_edgeVertex e 0) (realizeOpposite_edgeVertex e 1)
    (he 0) (he 1)
  have h' := homMap_comp (realizedOppositeEdge_functor e).symm h₀ h₁
    (congrArg op (vertex_map R V e' (intervalVertex 1)))
    (congrArg op (vertex_map R V e' (intervalVertex 0)))
    (he 0) (he 1)
  rw [realizedEdge, Category.assoc]
  change intervalPoint ≫ (homMap ((R).map e) (vertex_map R V e (intervalVertex 0))
    (vertex_map R V e (intervalVertex 1)) ≫ homMap (realizeOpposite X)
      (realizeOpposite_edgeVertex e 0) (realizeOpposite_edgeVertex e 1)) = _
  -- Use the two factorizations of the same enriched functor on the marked Hom.
  erw [h, ← h', ← Category.assoc, hp, realizedEdge]
  rfl

private abbrev reverseZero (n : ℕ) : (0 : Fin (n + 2)).rev = Fin.last (n + 1) :=
  Fin.rev_zero _

/-- The same final-fiber vertex as a vertex of the first reversed fiber. -/
def reversedFinalVertex {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    ((cartesianMappingSimplexCovariantDiagram D).obj 0) _⦋0⦌ :=
  SSet.opObjEquiv.symm (cast (congrArg (fun i ↦ (D.obj (op i)) _⦋0⦌) (reverseZero n).symm) y)

private theorem reverseDegenerateCoordinate {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    {i j : Fin (n + 2)} (h : i = j) (y : (D.obj (op i)) _⦋0⦌) :
    HEq (SSet.opObjEquiv.symm
      (cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) h) ((D.obj (op i)).σ 0 y)))
      ((D.obj (op i)).op.σ 0 (SSet.opObjEquiv.symm y)) := by
  subst j
  simp only [cast_eq, SSet.op_σ, Equiv.apply_symm_apply]
  rfl

private theorem reverseDegenerateVertex {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    {i j : Fin (n + 2)} (h : i = j) (y : (D.obj (op i)) _⦋0⦌) :
    HEq ((D.obj (op i)).op.σ 0 (SSet.opObjEquiv.symm y))
      ((D.obj (op j)).op.σ 0 (SSet.opObjEquiv.symm
        (cast (congrArg (fun k ↦ (D.obj (op k)) _⦋0⦌) h) y))) := by
  subst j
  rfl

/-- The literal final marked edge reverses to the literal first marked edge. -/
theorem markedFinalEdge_opposite {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) :
    MarkedSSet.unopEdge (markedFinalEdge D y ≫ (cartesianMappingSimplexOppositeIso D).hom) =
      markedInitialEdge (cartesianMappingSimplexCovariantDiagram D) (reversedFinalVertex D y) := by
  apply SSet.yonedaEquiv.injective
  let A := cartesianMappingSimplexCovariantDiagram D
  let z : (covariantMappingSimplex A) _⦋1⦌ :=
    ⟨initialBaseEdge n, (A.obj 0).σ 0 (reversedFinalVertex D y)⟩
  have hz : SSet.yonedaEquiv (markedInitialEdge A (reversedFinalVertex D y)) = z := by
    erw [markedInitialEdge, covariantMappingSimplexMarkedEdgeEquiv_apply_val]
    exact Equiv.apply_symm_apply _ z
  rw [hz]
  erw [MarkedSSet.yonedaEquiv_unopEdge, SSet.yonedaEquiv_comp, markedFinalEdge,
    Equiv.apply_symm_apply, cartesianMappingSimplexOppositeIso_hom_app]
  refine Sigma.ext (finalBaseEdge_rev n) ?_
  exact (reverseDegenerateCoordinate D (mappingSimplexFirstVertex_rev (finalBaseEdge n)).symm y).trans
    (reverseDegenerateVertex D (reverseZero n).symm y)

private def reverseVertex {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (x : (cartesianMappingSimplex D) _⦋0⦌) :
    (covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)) _⦋0⦌ :=
  SSet.opObjEquiv ((cartesianMappingSimplexOppositeIso D).hom.app (op ⦋0⦌) x)

private theorem reverseVertex_projection {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (x : (cartesianMappingSimplex D) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection
      (cartesianMappingSimplexCovariantDiagram D)).app (op ⦋0⦌) (reverseVertex D x)) =
      (stdSimplex.obj₀Equiv ((cartesianMappingSimplexProjection D).app (op ⦋0⦌) x)).rev := by
  obtain ⟨f, y⟩ := x
  unfold reverseVertex
  rw [cartesianMappingSimplexOppositeIso_hom_app]
  change (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map f))).toOrderHom 0 =
    ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm f)).toOrderHom 0).rev
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, SimplexCategory.rev_map_apply]
  rfl

private def postcompose {C : SmallSimplicialCategory.{u}} (x y z : C)
    (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  (ρ_ _).inv ≫ (_ ◁ a) ≫ eComp SSet.{u} x y z

private def precompose {C : SmallSimplicialCategory.{u}} (x y z : C)
    (a : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (y ⟶[SSet.{u}] z) ⟶ (x ⟶[SSet.{u}] z) :=
  (λ_ _).inv ≫ (a ▷ _) ≫ eComp SSet.{u} x y z

private theorem precompose_eq_edgePrecomp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    precompose (v (edgeVertex e 0)) (v (edgeVertex e 1)) (v x) (realizedEdge e) = edgePrecomp e x := by
  simp only [precompose, edgePrecomp, ← Category.assoc]
  congr 1

private theorem homMap_postcompose {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y z : C} {x' y' z' : D} (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z')
    (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    postcompose x y z a ≫ homMap F hx hz =
      homMap F hx hy ≫ postcompose x' y' z' (a ≫ homMap F hy hz) := by
  subst x' y' z'
  simp only [homMap, eqToHom_refl, Category.comp_id, postcompose, Category.assoc, F.map_comp,
    whiskerLeft_comp_tensorHom_assoc, rightUnitor_inv_comp_tensorHom_assoc]

private theorem postcompose_opposite {C : SmallSimplicialCategory.{u}}
    (x y z : NativeCoherentOpposite.O C) (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    postcompose x y z a = precompose z.unop y.unop x.unop a := by
  let A := (y.unop ⟶[SSet.{u}] x.unop)
  let B := (z.unop ⟶[SSet.{u}] y.unop)
  change (ρ_ A).inv ≫ (A ◁ a) ≫ (β_ A B).hom ≫ eComp SSet.{u} z.unop y.unop x.unop =
    (λ_ A).inv ≫ (a ▷ A) ≫ eComp SSet.{u} z.unop y.unop x.unop
  let k := eComp SSet.{u} z.unop y.unop x.unop
  have h : (A ◁ (a : 𝟙_ SSet.{u} ⟶ B)) ≫ (β_ A B).hom ≫ k =
      (β_ A (𝟙_ SSet.{u})).hom ≫ (a ▷ A) ≫ k :=
    braiding_naturality_right_assoc A (a : 𝟙_ SSet.{u} ⟶ B) k
  exact (congrArg (fun f ↦ (ρ_ A).inv ≫ f) h).trans
    (rightUnitor_inv_braiding_assoc A ((a ▷ A) ≫ k))

/-- The original Hom map of postcomposition commutes with the reversed
precomposition map and the two marked Hom maps of the native comparison. -/
theorem edgePostcomp_opposite {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) (x : X.op _⦋0⦌) :
    edgePostcomp e x ≫ homMap (coherentRealizationOpIso.hom.app X)
      (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 1) =
    homMap (coherentRealizationOpIso.hom.app X) (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 0) ≫
      edgePrecomp (MarkedSSet.unopEdge e) (SSet.opObjEquiv x) := by
  refine (homMap_postcompose _ (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 0)
    (realizeOpposite_edgeVertex e 1) (realizedEdge e)).trans ?_
  rw [realizeOpposite_realizedEdge]
  exact congrArg (_ ≫ ·) ((postcompose_opposite _ _ _ _).trans (precompose_eq_edgePrecomp _ _))

private theorem edgePostcomp_weakEquivalence_iff_opposite {X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X.op) (x : X.op _⦋0⦌) :
    simplicialGeometricWeakEquivalences (edgePostcomp e x) ↔
      simplicialGeometricWeakEquivalences (edgePrecomp (MarkedSSet.unopEdge e) (SSet.opObjEquiv x)) := by
  let eX := coherentRealizationOpIso.app X
  let left := homMap eX.hom (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 0)
  let right := homMap eX.hom (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 1)
  let := CoherentWeight.isIso_homMap_iso eX (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 0)
  let := CoherentWeight.isIso_homMap_iso eX (realizeOpposite_vertex x) (realizeOpposite_edgeVertex e 1)
  have h : edgePostcomp e x ≫ right = left ≫ edgePrecomp (MarkedSSet.unopEdge e) (SSet.opObjEquiv x) :=
    edgePostcomp_opposite e x
  erw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map right), ← Functor.map_comp, h,
    Functor.map_comp, isIso_comp_left_iff]
  rfl

private theorem edgePostcomp_weakEquivalence_iff_of_iso {X Y : SSet.{u}}
    (f : X ≅ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (edgePostcomp e x) ↔
      simplicialGeometricWeakEquivalences (edgePostcomp (e ≫ f.hom) (f.hom.app _ x)) := by
  let F := (R).mapIso f
  let hx := vertex_map R V f.hom x
  let h₀ := vertex_map R V f.hom (edgeVertex e 0)
  let h₁ := vertex_map R V f.hom (edgeVertex e 1)
  let left := homMap F.hom hx h₀
  let right := homMap F.hom hx h₁
  let := CoherentWeight.isIso_homMap_iso F hx h₀
  let := CoherentWeight.isIso_homMap_iso F hx h₁
  have h : edgePostcomp e x ≫ right = left ≫ edgePostcomp (e ≫ f.hom) (f.hom.app _ x) := by
    have h' := homMap_postcompose F.hom hx h₀ h₁ (realizedEdge e)
    have hh := realizedEdge_naturality f.hom e
    change realizedEdge e ≫ homMap F.hom h₀ h₁ = realizedEdge (e ≫ f.hom) at hh
    rw [hh] at h'
    exact h'
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map right), ← Functor.map_comp, h,
    Functor.map_comp, isIso_comp_left_iff]

/-- HTT Lemma 3.2.2.9. The actual final marked edge gives a geometric weak
equivalence by postcomposition from every vertex outside the final fiber. -/
theorem markedFinalEdge_weakEquivalence {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u})
    (y : (D.obj (op (Fin.last (n + 1)))) _⦋0⦌) (x : (cartesianMappingSimplex D) _⦋0⦌)
    (hx : stdSimplex.obj₀Equiv ((cartesianMappingSimplexProjection D).app (op ⦋0⦌) x) ≠ Fin.last (n + 1)) :
    simplicialGeometricWeakEquivalences (edgePostcomp (markedFinalEdge D y) x) := by
  apply (edgePostcomp_weakEquivalence_iff_of_iso (cartesianMappingSimplexOppositeIso D) _ _).2
  apply (edgePostcomp_weakEquivalence_iff_opposite _ _).2
  rw [markedFinalEdge_opposite]
  apply markedInitialEdge_weakEquivalence
  change stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection
      (cartesianMappingSimplexCovariantDiagram D)).app (op ⦋0⦌) (reverseVertex D x)) ≠ 0
  rw [reverseVertex_projection]
  intro h
  exact hx (Fin.rev_injective (h.trans (Fin.rev_last _).symm))

end

end HigherToposTheory.CartesianMappingSimplexFinalEdge
