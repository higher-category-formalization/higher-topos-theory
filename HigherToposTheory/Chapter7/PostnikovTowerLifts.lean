module

public import HigherToposTheory.Chapter7.PostnikovTowerShift
public import HigherToposTheory.Chapter4.IdempotentCoherence
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter7.PostnikovTowerLimits
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter5.PostnikovTowers

/-!
# Lifting compatible families through limit towers

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed pp. 720–721), the case `m = 0` of the implication (2) ⇒ (1) uses the
functor `F = Map(U, -)` corepresented by an object `U`: a point of `F(X(0))` is lifted successively
to points of `F(X(k))`, "and thereby obtain[s] a point in `F(X(∞)) ≃ holim{F(X(n))}`". This uses
that `Map(U, -)` carries the limit tower to a limit of spaces, and that for a tower of spaces a
sequence of compatible components comes from a component of the limit (the `π₀`-part of the
Milnor sequence).

We prove the combined statement directly in the quasicategory, without passing to Kan complexes:
`IsLimitTower.exists_lift` says that a family of morphisms `ψ k : x ⟶ F(k)` which is compatible up
to homotopy with the steps `F(k + 1) ⟶ F(k)` lifts to a morphism `φ : x ⟶ F(∞)` with
`F(∞ → k) ∘ φ ≃ ψ k` for every `k`.

## Method

The spine `L ⊆ N(ℤ_{≥ 0})` (the edges `n → n + 1`) is cofinal (`isCofinal_natSpine_ι`), so the
restriction of the limit cone of the tower to `Δ⁰ ⋆ Lᵒᵖ` is again a limit cone. The homotopies
`ψ (k + 1) ≫ F(k + 1 → k) ≃ ψ k` are triangles `Δ⁰ ⋆ Δ¹ ⟶ X`, which glue to a cone
`Δ⁰ ⋆ Lᵒᵖ ⟶ X` with apex `x` (`exists_join_natSpineOp_of_cells`). Finality of the limit cone in
the overcategory gives the comparison morphism `φ`, together with the triangles at each vertex.

## Main results

* `natSpineOpEdge`, `natSpineOp_hom_ext`: the edges `n + 1 → n` of `Lᵒᵖ` determine maps out of it.
* `exists_join_natSpineOp_of_cells`: gluing cells `V ⋆ Δ¹ ⟶ C` to a map `V ⋆ Lᵒᵖ ⟶ C`.
* `IsLimitTower.exists_lift`: lifting homotopy-compatible families through a limit tower.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (opEdgeMap opVertexMap opEdgeMap_endpoint opEdgeMap_comp
  opEdgeMap_opEdgeMap_hom simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInr)
open LeanFormalizations.Quasicategories (IsFinal simplicialJoinStdIso simplicialJoinStdIso_naturality
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialJoinInl_naturality
  simplicialJoinInr_naturality)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerIndexVertex pretowerNerve pretowerIndex
  pretowerIndexIncl pretowerNerveEdge pretowerIndexEdge pretowerIndexEdge_comp_incl_assoc)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Cones over the opposite of the countable spine -/

/-- The edge `n + 1 → n` of the opposite `Lᵒᵖ` of the countable spine `L ⊆ N(ℤ_{≥ 0})`. -/
def natSpineOpEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ opFunctor.obj (natSpine.{u} : SSet.{u}) :=
  opEdgeMap (natSpineSucc n)

theorem natSpineOpEdge_target_source (n : ℕ) :
    stdSimplex.δ (1 : Fin 2) ≫ natSpineOpEdge.{u} n =
      stdSimplex.δ (0 : Fin 2) ≫ natSpineOpEdge (n + 1) := by
  rw [natSpineOpEdge, natSpineOpEdge, opEdgeMap_endpoint, opEdgeMap_endpoint]
  exact congrArg opVertexMap (natSpineSucc_target_source n)

/-- Maps out of `Lᵒᵖ` are determined by the edges `n + 1 → n`. -/
theorem natSpineOp_hom_ext {C : SSet.{u}} {f g : opFunctor.obj (natSpine.{u} : SSet.{u}) ⟶ C}
    (h : ∀ n, natSpineOpEdge n ≫ f = natSpineOpEdge n ≫ g) : f = g := by
  let ι := (SSet.opFunctorCompOpFunctorIso.{u}.app (natSpine.{u} : SSet.{u})).inv
  have hO : ι ≫ opFunctor.map f = ι ≫ opFunctor.map g := by
    apply natSpine_hom_ext
    intro n
    have hn := congrArg opEdgeMap (h n)
    rw [opEdgeMap_comp, opEdgeMap_comp, natSpineOpEdge] at hn
    have key (k : opFunctor.obj (natSpine.{u} : SSet.{u}) ⟶ C) :
        natSpineSucc n ≫ ι ≫ opFunctor.map k =
          opEdgeMap (opEdgeMap (natSpineSucc n)) ≫ opFunctor.map k := by
      rw [← Category.assoc]
      congr 1
      conv_lhs => rw [← opEdgeMap_opEdgeMap_hom (natSpineSucc n)]
      rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (Iso.hom_inv_id (SSet.opFunctorCompOpFunctorIso.{u}.app _))).trans
        (Category.comp_id _)
    exact (key f).trans (hn.trans (key g).symm)
  have hfac (k : opFunctor.obj (natSpine.{u} : SSet.{u}) ⟶ C) :
      k = (SSet.opFunctorCompOpFunctorIso.{u}.app _).inv ≫ opFunctor.map (opFunctor.map k) ≫
        (SSet.opFunctorCompOpFunctorIso.{u}.app C).hom := by
    rw [Iso.eq_inv_comp]
    exact (SSet.opFunctorCompOpFunctorIso.{u}.hom.naturality k).symm
  have hO' : opFunctor.map f = opFunctor.map g :=
    (Iso.cancel_iso_inv_left (SSet.opFunctorCompOpFunctorIso.{u}.app _) _ _).1 hO
  rw [hfac f, hfac g, hO']

theorem natSpineOpEdge_comp_opFunctor_map {C : SSet.{u}} (D : (natSpine.{u} : SSet.{u}) ⟶ C.op)
    (n : ℕ) : natSpineOpEdge n ≫ opFunctor.map D ≫ (SSet.opFunctorCompOpFunctorIso.{u}.app C).hom =
      opEdgeMap (natSpineSucc n ≫ D) ≫ (SSet.opFunctorCompOpFunctorIso.{u}.app C).hom := by
  rw [natSpineOpEdge, opEdgeMap_comp, Category.assoc]

/-- Assemble a diagram `V ⋆ Lᵒᵖ ⟶ C` from cells `V ⋆ Δ¹ ⟶ C` on the edges `n + 1 → n` of the
opposite `Lᵒᵖ` of the countable spine, with the left factor `V` fixed. For `V = Δ⁰` the cells are
the triangles of a cone over a sequence of edges `⋯ → x(n + 1) → x(n) → ⋯ → x(0)`. -/
theorem exists_join_natSpineOp_of_cells {V C : SSet.{u}} (v : V ⟶ C)
    (s : ℕ → (simplicialJoin V (Δ[1] : SSet.{u}) ⟶ C))
    (hv : ∀ n, simplicialJoinInl V _ ≫ s n = v)
    (hs : ∀ n,
      simplicialJoinBifunctor.map (Prod.mkHom (𝟙 V) (stdSimplex.δ (1 : Fin 2))) ≫ s n =
      simplicialJoinBifunctor.map (Prod.mkHom (𝟙 V) (stdSimplex.δ (0 : Fin 2))) ≫ s (n + 1)) :
    ∃ f : simplicialJoin V (opFunctor.obj (natSpine.{u} : SSet.{u})) ⟶ C,
      simplicialJoinInl V _ ≫ f = v ∧
      ∀ n, simplicialJoinBifunctor.map (Prod.mkHom (𝟙 V) (natSpineOpEdge n)) ≫ f = s n := by
  let U := simplicialUndercategory v
  let e (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ U :=
    (simplicialUndercategoryHomEquiv v (Δ[1] : SSet.{u})).symm ⟨s n, hv n⟩
  have heval (n : ℕ) : (simplicialUndercategoryHomEquiv v _ (e n)).val = s n :=
    congrArg Subtype.val ((simplicialUndercategoryHomEquiv v _).apply_symm_apply ⟨s n, hv n⟩)
  have hface (n : ℕ) : stdSimplex.δ (1 : Fin 2) ≫ e n = stdSimplex.δ (0 : Fin 2) ≫ e (n + 1) := by
    apply (simplicialUndercategoryHomEquiv v _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
      heval, heval]
    exact hs n
  let e' (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ U.op := opEdgeMap (e n)
  have he' (n : ℕ) : stdSimplex.δ (0 : Fin 2) ≫ e' n = stdSimplex.δ (1 : Fin 2) ≫ e' (n + 1) := by
    simp only [e']
    rw [opEdgeMap_endpoint, opEdgeMap_endpoint]
    exact congrArg opVertexMap (hface n)
  let D : opFunctor.obj (natSpine.{u} : SSet.{u}) ⟶ U :=
    opFunctor.map (natSpineDiagram e' he') ≫ (SSet.opFunctorCompOpFunctorIso.{u}.app U).hom
  have hD (n : ℕ) : natSpineOpEdge n ≫ D = e n := by
    simp only [D]
    rw [natSpineOpEdge_comp_opFunctor_map, natSpineSucc_diagram]
    exact opEdgeMap_opEdgeMap_hom (e n)
  let E := simplicialUndercategoryHomEquiv v (opFunctor.obj (natSpine.{u} : SSet.{u}))
  refine ⟨(E D).val, (E D).property, fun n ↦ ?_⟩
  rw [← simplicialUndercategoryHomEquiv_naturality, hD, heval]

/-! ### Lifting compatible families through limit towers -/

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private theorem joinStdIso_zero_one_face (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ := by
  have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have hδ : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by
    fin_cases i <;> decide
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat

private theorem joinStdIso_zero_one_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr]
  rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) from by decide]
  rfl

private theorem natSpineSucc_comp_ι (n : ℕ) :
    natSpineSucc.{u} n ≫ natSpine.{u}.ι = pretowerNerveEdge.{u} n.le_succ := by
  have hι : natSpineSucc.{u} n ≫ natSpine.{u}.ι = SSet.yonedaEquiv.symm (natSuccEdge n) :=
    SSet.yonedaEquiv_symm_comp _ _
  rw [hι, pretowerNerveEdge]

private theorem natSpineOpEdge_comp_opFunctor_ι (n : ℕ) :
    natSpineOpEdge.{u} n ≫ opFunctor.map natSpine.{u}.ι = pretowerIndexEdge.{u} n.le_succ := by
  rw [natSpineOpEdge, ← opEdgeMap_comp, natSpineSucc_comp_ι]
  rfl

private theorem pretowerEdge_succ_target (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ pretowerIndexEdge.{u} n.le_succ = SSet.const (pretowerIndexVertex.{u} n) := by
  rw [δ_zero_comp_eq_const]
  rfl

private def opOpIso' (X : SSet.{u}) : opFunctor.obj (opFunctor.obj X) ≅ X :=
  SSet.opEquivalence.{u}.counitIso.app X

private theorem opOpIso'_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctor.map (opFunctor.map f) ≫ (opOpIso' Y).hom = (opOpIso' X).hom ≫ f :=
  SSet.opEquivalence.{u}.counitIso.hom.naturality f

private theorem isCofinal_opFunctor_map_natSpine :
    IsCofinal (opFunctor.map (opFunctor.map natSpine.{u}.ι)) := by
  have h : opFunctor.map (opFunctor.map natSpine.{u}.ι) =
      (opOpIso' (natSpine.{u} : SSet.{u})).hom ≫ natSpine.{u}.ι ≫
        (opOpIso' pretowerNerve.{u}).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact opOpIso'_hom_naturality _
  rw [h]
  exact (isCofinal_of_isIso _).comp (isCofinal_natSpine_ι.comp (isCofinal_of_isIso _))

private theorem simplex_face_eq {X : SSet.{u}} (σ : X _⦋2⦌) (i : Fin 3) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (X.δ i σ) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Lifting compatible families through a limit tower.** Let `F` be a limit tower in a
quasicategory `X`, and let `ψ k : x ⟶ F(k)` be morphisms which are compatible up to homotopy with
the steps `F(k + 1) ⟶ F(k)`. Then there is a morphism `φ : x ⟶ F(∞)` with
`F(∞ → k) ∘ φ ≃ ψ k` for every `k`.

In terms of the mapping spaces `Map(x, -)`, this is the surjectivity of
`π₀ Map(x, F(∞)) ⟶ lim_k π₀ Map(x, F(k))`, the `π₀`-part of the Milnor sequence for the
tower `Map(x, F(∞)) ≃ holim_k Map(x, F(k))`. It is used in the proof of HTT Proposition 7.2.1.10
(printed p. 720): "we can lift this point successively to each `F(X(k))` and thereby obtain a point
in `F(X(∞)) ≃ holim{F(X(n))}`." The proof glues the homotopies into a cone over the countable
spine of `N(ℤ_{≥ 0})^op`, which is cofinal, and compares it with the limit cone. -/
theorem IsLimitTower.exists_lift {X : SSet.{u}} [X.Quasicategory] {F : postnikovIndex.{u} ⟶ X}
    (hF : IsLimitTower F) {x : X _⦋0⦌}
    (ψ : ∀ k : ℕ, Edge x (F.app (op ⦋0⦌) (postnikovNatVertex.{u} k)))
    (hψ : ∀ k : ℕ, homMk (ψ (k + 1)) ≫ homMk (towerStep F k) = homMk (ψ k)) :
    ∃ φ : Edge x (F.app (op ⦋0⦌) postnikovTopVertex.{u}),
      ∀ k : ℕ, homMk φ ≫ homMk (towerLeg F k) = homMk (ψ k) := by
  have hcs (k : ℕ) := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hψ k)
  let cs (k : ℕ) := (hcs k).some
  let σ (k : ℕ) : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (cs k).simplex
  let s (k : ℕ) : simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ X :=
    (simplicialJoinStdIso 0 1).hom ≫ σ k
  have hs_face (k : ℕ) (i : Fin 2) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫ s k =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ ≫ σ k := by
    simp only [s]
    rw [← Category.assoc, joinStdIso_zero_one_face, Category.assoc]
  have hs₁ (k : ℕ) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ 1) ≫ s k =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (ψ (k + 1)).edge := by
    rw [hs_face, Fin.succ_one_eq_two, simplex_face_eq, (cs k).d₂]
  have hs₀ (k : ℕ) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ 0) ≫ s k =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (ψ k).edge := by
    rw [hs_face, Fin.succ_zero_eq_one, simplex_face_eq, (cs k).d₁]
  have hv (k : ℕ) : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ s k = SSet.const x := by
    have h := simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ.{u} (1 : Fin 2))
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hs₁, ← δ_one_comp_simplicialJoinStdIso_zero_zero_inv, Category.assoc,
      Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact (ψ (k + 1)).src_eq
  obtain ⟨f, hf, hcell⟩ := exists_join_natSpineOp_of_cells (SSet.const x) s hv
    (fun k ↦ (hs₁ k).trans (hs₀ (k + 1)).symm)
  -- The spine cone of the limit tower.
  let K := opFunctor.obj (natSpine.{u} : SSet.{u})
  let g : K ⟶ pretowerIndex.{u} := opFunctor.map natSpine.{u}.ι
  let tc : simplicialJoin (Δ[0] : SSet.{u}) pretowerIndex.{u} ⟶ X := towerCone F
  let cL : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ tc
  have hcL : IsLimitDiagram cL :=
    (isLimitDiagram_restrict_iff_of_op_cofinal isCofinal_opFunctor_map_natSpine (towerCone F)).1 hF
  let q := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ cL
  have hq : q = g ≫ pretowerIndexIncl.{u} ≫ F := by
    have h := simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) g
    change simplicialJoinInr _ K ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ g) ≫ tc = _
    rw [reassoc_of% h]
    change g ≫ simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerCone F = _
    rw [simplicialLeftConeDiagram_towerCone]
  have hfq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = q := by
    apply natSpineOp_hom_ext
    intro n
    have hR : natSpineOpEdge n ≫ q = SSet.yonedaEquiv.symm (towerStep F n).edge := by
      rw [hq, yonedaEquiv_symm_towerStep_edge, ← pretowerIndexEdge_comp_incl_assoc,
        ← natSpineOpEdge_comp_opFunctor_ι, Category.assoc]
    rw [hR, ← Category.assoc, ← simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})),
      Category.assoc, hcell]
    simp only [s]
    rw [← Category.assoc, joinStdIso_zero_one_inr, simplex_face_eq, (cs n).d₀]
  -- Compare the glued cone with the limit cone.
  let : (simplicialOvercategory q).Quasicategory := quasicategory_simplicialOvercategory q
  let π := simplicialOvercategoryProjection q
  let v := (simplicialOvercategoryVertexEquiv q).symm ⟨f, hfq⟩
  let v' := (simplicialOvercategoryVertexEquiv q).symm ⟨cL, rfl⟩
  have hv' : IsFinal (simplicialOvercategory q) v' := by
    change IsInfinityLimit q v'
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hcL
  obtain ⟨e₁, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hv' v
  let e : Edge v v' := Edge.mk e₁ he₀ he₁
  let E := (simplicialOvercategoryHomEquiv q Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hK (i : Fin 2) (w : (simplicialOvercategory q) _⦋0⦌)
      (hw : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ E =
        (simplicialOvercategoryVertexEquiv q w).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hw,
      simplicialOvercategoryHomEquiv_naturality]
  have hE₀ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ E = f :=
    (hK 1 v e.δ_one_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  have hE₁ : simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ E = cL :=
    (hK 0 v' e.δ_zero_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  have hπ (w : (simplicialOvercategory q) _⦋0⦌) :
      π.app (op ⦋0⦌) w = SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ (simplicialOvercategoryVertexEquiv q w).val) := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hπv : π.app (op ⦋0⦌) v = x := by
    rw [hπ, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ f) = x
    rw [hf, SSet.yonedaEquiv_const]
  have hπv' : π.app (op ⦋0⦌) v' = F.app (op ⦋0⦌) postnikovTopVertex.{u} := by
    rw [hπ, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ cL) = _
    change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ tc) = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    change SSet.yonedaEquiv (simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerCone F) = _
    rw [simplicialLeftConePoint_towerCone, SSet.yonedaEquiv_const]
  let φ := (e.map π).ofEq hπv hπv'
  have hφ : SSet.yonedaEquiv.symm φ.edge = simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ E := by
    change SSet.yonedaEquiv.symm (π.app _ e.edge) = _
    rw [← simplicialOvercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_comp]
  refine ⟨φ, fun k ↦ ?_⟩
  let i : (Δ[0] : SSet.{u}) ⟶ K := stdSimplex.δ 0 ≫ natSpineOpEdge k
  have hig : i ≫ g = SSet.const (pretowerIndexVertex.{u} k) := by
    simp only [i, g]
    rw [Category.assoc, natSpineOpEdge_comp_opFunctor_ι, pretowerEdge_succ_target]
  let T : (Δ[2] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 1 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ i) ≫ E
  have hswap (j : Fin 2) :
      simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ i) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 K) := by
    simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  refine homMk_comp_of_simplex T ?_ ?_ ?_
  · rw [hφ]
    dsimp only [T]
    rw [← Category.assoc, δ_two_comp_simplicialJoinStdIso_one_zero_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [yonedaEquiv_symm_towerLeg_edge]
    dsimp only [T]
    rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc,
      reassoc_of% (hswap 0), hE₁]
    simp only [cL]
    have hm : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (pretowerIndexVertex.{u} k)) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, hig]
    rw [reassoc_of% hm]
    change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (pretowerIndexVertex.{u} k)) ≫ towerLeftConeIso.{u}.hom ≫ F = _
    have := congrArg (· ≫ F) (towerLeftConeIso_leg.{u} k)
    simp only [Category.assoc] at this
    exact this
  · dsimp only [T]
    rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc,
      reassoc_of% (hswap 1), hE₀]
    have hm : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ 0) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ natSpineOpEdge k) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]
    rw [hm, Category.assoc, hcell, hs₀, Iso.inv_hom_id_assoc]

/-! ### Legs and steps -/

/-- The legs of a tower are compatible with its steps: `F(∞ → k) ≃ F(k + 1 → k) ∘ F(∞ → k + 1)`. -/
theorem homMk_towerLeg_succ_comp_towerStep {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k : ℕ) :
    homMk (towerLeg F (k + 1)) ≫ homMk (towerStep F k) = homMk (towerLeg F k) := by
  have hkk : ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ (ULift.up (k + 1) : ULift.{u} ℕ) :=
    WithTop.coe_le_coe.2 (ULift.up_le.2 k.le_succ)
  let τ : (Δ[2] : SSet.{u}) ⟶ postnikovNerve.{u} :=
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂ (homOfLE hkk) (homOfLE (le_top : _ ≤ (⊤ : postnikovPoset.{u}))) :
        postnikovNerve.{u} _⦋2⦌)
  let τ' : (Δ[2] : SSet.{u}) ⟶ postnikovIndex.{u} := (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map τ
  have hface (i : Fin 3) : stdSimplex.δ i ≫ τ' = opEdgeMap (stdSimplex.δ i.rev ≫ τ) := by
    have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [SimplexCategory.rev_map_δ] at h
    change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) at h
    simp only [τ', opEdgeMap]
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
      postnikovNerveEdge (b := ((ULift.up (k + 1) : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤)
        le_top := by
    apply SSet.yonedaEquiv.injective
    rw [postnikovNerveEdge]
    erw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
      postnikovNerveEdge (b := ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤)
        le_top := by
    apply SSet.yonedaEquiv.injective
    rw [postnikovNerveEdge]
    erw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = postnikovNerveEdge hkk := by
    apply SSet.yonedaEquiv.injective
    rw [postnikovNerveEdge]
    erw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  refine homMk_comp_of_simplex (τ' ≫ F) ?_ ?_ ?_
  · rw [yonedaEquiv_symm_towerLeg_edge, ← Category.assoc, hface,
      show (2 : Fin 3).rev = 0 from rfl, hτ0]
    rfl
  · rw [yonedaEquiv_symm_towerStep_edge, ← Category.assoc, hface,
      show (0 : Fin 3).rev = 2 from rfl, hτ2]
    rfl
  · rw [yonedaEquiv_symm_towerLeg_edge, ← Category.assoc, hface,
      show (1 : Fin 3).rev = 1 from rfl, hτ1]
    rfl

/-! ### Lifting along `n`-connective morphisms -/

/-- An object `V` *has lifts along `n`-connective morphisms* if for every `n`-connective morphism
`s : x ⟶ y` every morphism `V ⟶ y` factors through `s` up to homotopy. For `n = ∞` this is
`HasInfinityConnectiveLifts`. -/
@[expose] def HasNConnectiveLifts {C : SSet.{u}} (n : WithBot (WithTop ℕ)) (V : C _⦋0⦌) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (s : Edge x y), IsNConnective n s →
    ∀ g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk y,
      ∃ l : HomotopyCategory.mk V ⟶ HomotopyCategory.mk x, l ≫ homMk s = g

/-- **Lifts from homotopy dimension.** If the slice `C_{/U}` has homotopy dimension `≤ n`, then
every morphism `U ⟶ y` lifts along every `n`-connective morphism `x ⟶ y`: the pullback of
`x ⟶ y` to `U` is an `n`-connective object of `C_{/U}`, so it has a section. This is the form of
HTT Lemma 7.2.1.7 used in the proof of HTT Proposition 7.2.1.10 ("`F` carries `n`-connective
morphisms to effective epimorphisms"). -/
theorem HasHomotopyDimensionLE.hasNConnectiveLifts {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {U : C _⦋0⦌} {n : WithBot ℕ}
    (hU : HasHomotopyDimensionLE (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id U)) n) :
    HasNConnectiveLifts (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) U := by
  let := hC.quasicategory
  intro x y s hs g
  obtain ⟨g, rfl⟩ : ∃ e : Edge U y, homMk e = g :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration g
  let v := overcategoryVertex s
  have hv : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) (overVertexEdgeStruct y v) :=
    (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex s) _).2 hs
  let m := overVertexEdgeStruct U (P.functor.app (op ⦋0⦌) v)
  have hm : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) m := hC.isNConnective_functor P v hv
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex (f := m) (g := Edge.id U) (h := m) (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  have he' : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) e :=
    (isNConnective_iff_map_sliceProjection _ hC.exists_isInfinityColimit e _).2
      ((isNConnective_iff_of_areHomotopic he _).2 hm)
  obtain ⟨σ⟩ := hU _ e he'
  obtain ⟨l, hl⟩ := exists_comp_homMk_eq_of_edge σ
  let r := (P.edge v).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex s)
  have hsq : homMk m ≫ homMk g = homMk r ≫ homMk s :=
    homMk_comp_eq_of_square (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v)
      (P.objectSquare_zero v).symm (P.objectSquare_one v).symm (by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex])
  exact ⟨l ≫ homMk r, by
    rw [Category.assoc, ← hsq, reassoc_of% hl, HomotopyCategory.homMk_id, Category.id_comp]⟩

/-! ### The case `m = 0` of the proof of HTT Proposition 7.2.1.10 -/

/-- **The case `m = 0` in the proof of HTT Proposition 7.2.1.10, relative to covers.** Let `X` have
the exactness properties `ConnectivityAmbient` of an ∞-topos, and suppose that every object `y`
of `X` admits an effective epimorphism `W ⟶ y` from an object `W` which has lifts along
`n`-connective morphisms. Then in every limit tower whose steps `F(j + 1) ⟶ F(j)` are
`j`-connective, the leg `F(∞) ⟶ F(0)` is an effective epimorphism.

Following the source, a cover `W ⟶ F(n)` is lifted successively along the `n`-connective steps
`F(n + j + 1) ⟶ F(n + j)` and then to `F(∞)` (`IsLimitTower.exists_lift` for the shifted tower),
so the leg `F(∞) ⟶ F(n)` is an effective epimorphism. The remaining steps `F(k + 1) ⟶ F(k)`,
`k < n`, are effective epimorphisms. -/
theorem limitTowerBaseConnective_zero_of_covers {X : SSet.{u}} (hC : ConnectivityAmbient X)
    (n : ℕ)
    (hCover : ∀ y : X _⦋0⦌, ∃ (W : X _⦋0⦌) (c : Edge W y), IsEffectiveEpimorphism c ∧
      HasNConnectiveLifts (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W) :
    LimitTowerBaseConnective X 0 := by
  let := hC.quasicategory
  intro F hF hstep
  -- The steps of the shifted tower `F(n + j + 1) ⟶ F(n + j)` are `n`-connective.
  let F' := shiftTower F n
  have hs' (j : ℕ) : IsNConnective (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerStep F' j) :=
    (isNConnective_towerStep_shift_iff F n j _).2 ((hstep (j + n)).mono
      (by exact_mod_cast (show n ≤ 0 + (j + n) by omega)))
  obtain ⟨W, c, hc, hW⟩ := hCover (F'.app (op ⦋0⦌) (postnikovNatVertex.{u} 0))
  -- Successive lifts of the cover.
  obtain ⟨up, hup0, hup⟩ : ∃ up : ∀ j : ℕ, HomotopyCategory.mk W ⟶
      HomotopyCategory.mk (F'.app (op ⦋0⦌) (postnikovNatVertex.{u} j)),
      up 0 = homMk c ∧ ∀ j, up (j + 1) ≫ homMk (towerStep F' j) = up j :=
    ⟨fun j ↦ Nat.rec (motive := fun j ↦ HomotopyCategory.mk W ⟶
      HomotopyCategory.mk (F'.app (op ⦋0⦌) (postnikovNatVertex.{u} j)))
      (homMk c) (fun j u ↦ (hW (towerStep F' j) (hs' j) u).choose) j, rfl,
      fun j ↦ (hW (towerStep F' j) (hs' j) _).choose_spec⟩
  have hψ (j : ℕ) := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (up j)
  choose ψ hψ' using hψ
  obtain ⟨φ, hφ⟩ := (hF.shift n).exists_lift ψ (fun j ↦ by
    have h := hup j
    rw [← hψ', ← hψ'] at h
    exact h)
  have h0 : homMk φ ≫ homMk (towerLeg F' 0) = homMk c := by
    exact (hφ 0).trans ((hψ' 0).trans hup0)
  have hn : IsEffectiveEpimorphism (towerLeg F n) := by
    have h := (isNConnective_towerLeg_shift_iff F n 0 0).1
      ((isNConnective_zero_iff _).2 (hC.isEffectiveEpimorphism_of_comp h0 hc))
    rw [Nat.zero_add] at h
    exact (isNConnective_zero_iff _).1 h
  -- Descend along the steps `F(k + 1) ⟶ F(k)`.
  have hdown (k : ℕ) : IsEffectiveEpimorphism (towerLeg F k) →
      IsEffectiveEpimorphism (towerLeg F 0) := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      refine ih (hC.isEffectiveEpimorphism_comp (homMk_towerLeg_succ_comp_towerStep F k) hk ?_)
      exact (isNConnective_zero_iff _).1 ((hstep k).mono (by exact_mod_cast Nat.zero_le (0 + k)))
  exact (isNConnective_zero_iff _).2 (hdown n hn)

end

end HigherToposTheory
