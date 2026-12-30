module

public import HigherToposTheory.Chapter6.HomotopyGroupMaps
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
import all HigherToposTheory.Chapter6.HomotopyGroupMaps
import HigherToposTheory.Chapter6.ArrowClassPullbacks
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.IteratedConstantCones
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import all HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.ArrowsOverEdge

/-!
# Leibniz-cotensor connectivity for spheres

Let `C` be an ∞-category with the exactness properties of an ∞-topos (`ConnectivityAmbient C`),
and let `p : x ⟶ y` be an `(m + k)`-connective morphism of `C`. We prove that for every `k`-sphere
`Sᵏ = ∂Δ[k + 1]` and every base point `j` of `Sᵏ`:

1. The Leibniz-cotensor gap map `x ^ Sᵏ ⟶ x ×_y y ^ Sᵏ` is `m`-connective
   (`ConnectivityAmbient.isNConnective_leibnizCotensor_gapMap`).
2. The induced cotensor morphism `p ^ Sᵏ : x ^ Sᵏ ⟶ y ^ Sᵏ` is `m`-connective
   (`ConnectivityAmbient.isGapConnective_and_isNConnective_sphereCotensor`).

In particular, for `m = 1`, if `p : x ⟶ y` is `(k + 1)`-connective, then the Leibniz-cotensor gap
map `x ^ Sᵏ ⟶ x ×_y y ^ Sᵏ` is `1`-connective.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  simplicialJoinOpIso simplicialJoinOpIso_inl simplicialJoinOpIso_inr)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Weak equivalence `twoPoints ⋆ ∂Δ[n + 1] ⟶ ∂Δ[n + 2]` -/

section TwoPointsJoinSphere

/-- The opposite of the boundary `∂Δ[n]` is isomorphic to `∂Δ[n]`. -/
def boundaryOpIso (n : ℕ) : (∂Δ[n] : SSet.{u}).op ≅ ∂Δ[n] := by
  let e := stdSimplex.opIso.{u} ⦋n⦌
  let A : (Δ[n] : SSet.{u}).op.Subcomplex := (SSet.boundary.{u} n).op
  let B : (Δ[n] : SSet.{u}).Subcomplex := A.preimage e.inv
  let j : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← Subcomplex.image_eq_range, ← Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ B.ι = A.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hk : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv := Subcomplex.fromPreimage_ι _ _
  let e' : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := j
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]; simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]; simp) }
  exact e' ≪≫ Subcomplex.eqToIso (SSet.op_boundary.{u} n)

/-- The opposite of two points is isomorphic to two points. -/
def twoPointsOpIso : (twoPoints : SSet.{u}).op ≅ twoPoints := by
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.{u}.isEquivalence_functor
  exact (PreservesColimitPair.iso SSet.opFunctor (Δ[0] : SSet.{u}) Δ[0]).symm ≪≫
    coprod.mapIso (stdSimplex.opIso.{u} ⦋0⦌) (stdSimplex.opIso.{u} ⦋0⦌)

/-- The join of two points with an `n`-sphere maps to the `(n + 1)`-sphere, by taking the opposite
of `joinTwoPointsToSphere`. -/
def twoPointsJoinToSphere (n : ℕ) :
    simplicialJoin twoPoints (∂Δ[n + 1] : SSet.{u}) ⟶ (∂Δ[n + 2] : SSet.{u}) :=
  (simplicialJoinBifunctor.mapIso (twoPointsOpIso.symm.prod (boundaryOpIso (n + 1)).symm)).hom ≫
    (simplicialJoinOpIso (∂Δ[n + 1] : SSet.{u}) twoPoints).inv ≫
      SSet.opFunctor.map (joinTwoPointsToSphere.{u} n) ≫ (boundaryOpIso (n + 2)).hom

/-- The join of two points with an `n`-sphere is weakly equivalent to the `(n + 1)`-sphere. -/
theorem weakEquivalence_twoPointsJoinToSphere (n : ℕ) :
    simplicialGeometricWeakEquivalences (twoPointsJoinToSphere.{u} n) := by
  have h₁ : simplicialGeometricWeakEquivalences
      (simplicialJoinBifunctor.mapIso (twoPointsOpIso.{u}.symm.prod (boundaryOpIso.{u} (n + 1)).symm)).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have h₂ : simplicialGeometricWeakEquivalences
      (simplicialJoinOpIso (∂Δ[n + 1] : SSet.{u}) twoPoints).inv :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have h₃ : simplicialGeometricWeakEquivalences
      (SSet.opFunctor.map (joinTwoPointsToSphere.{u} n)) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2
      (weakEquivalence_joinTwoPointsToSphere.{u} n)
  have h₄ : simplicialGeometricWeakEquivalences (boundaryOpIso.{u} (n + 2)).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h₁
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h₂
      (simplicialGeometricWeakEquivalences.comp_mem _ _ h₃ h₄))

end TwoPointsJoinSphere

/-! ### Gap connectivity of squares in `Fun(Δ¹, C)` -/

section GapConnectivity

variable {C : SSet.{u}}

/-- An edge `F : v₀ ⟶ v₁` of `Fun(Δ¹, C)` (a square in `C`) is *`n`-gap-connective* if it factors
in `Ho(Fun(Δ¹, C))` as `Γ ≫ K`, where `K` is Cartesian for target evaluation (a pullback square),
`Γ` maps to an equivalence on targets, and `Γ` maps to an `n`-connective morphism on sources. -/
@[expose] def IsGapConnective (n : WithBot (WithTop ℕ))
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v₀ v₁) : Prop :=
  ∃ (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (Γ : Edge v₀ w) (K : Edge w v₁),
    homMk Γ ≫ homMk K = homMk F ∧
    IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm K.edge) ∧
    IsIso (homMk (Γ.map (arrowEndpoint C 1))) ∧
    IsNConnective n (Γ.map (arrowEndpoint C 0))

theorem IsGapConnective.mono {m n : WithBot (WithTop ℕ)}
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {F : Edge v₀ v₁}
    (hF : IsGapConnective n F) (hmn : m ≤ n) : IsGapConnective m F := by
  obtain ⟨w, Γ, K, hcomp, hK, hΓ₁, hΓ₀⟩ := hF
  exact ⟨w, Γ, K, hcomp, hK, hΓ₁, hΓ₀.mono hmn⟩

theorem isGapConnective_of_edge_eq {n : WithBot (WithTop ℕ)}
    {v₀ v₁ v₀' v₁' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {F : Edge v₀ v₁} {G : Edge v₀' v₁'} (hFG : F.edge = G.edge)
    (hF : IsGapConnective n F) : IsGapConnective n G := by
  obtain rfl : v₀ = v₀' := by rw [← F.src_eq, hFG, G.src_eq]
  obtain rfl : v₁ = v₁' := by rw [← F.tgt_eq, hFG, G.tgt_eq]
  rwa [← Edge.ext hFG]

private theorem arrowVertexEdge_arrowVertexOfEdge {a b : C _⦋0⦌} (f : Edge a b) :
    (arrowVertexEdge (arrowVertexOfEdge f)).edge = f.edge := by
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge f))) = f.edge
  rw [arrowVertexOfEdge, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

theorem isGapConnective_iff_of_homMk_eq {n : WithBot (WithTop ℕ)}
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {F G : Edge v₀ v₁}
    (h : homMk F = homMk G) : IsGapConnective n F ↔ IsGapConnective n G := by
  simp only [IsGapConnective, h]

theorem isGapConnective_iff_of_edge_eq {n : WithBot (WithTop ℕ)}
    {v₀ v₁ v₀' v₁' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {F : Edge v₀ v₁} {G : Edge v₀' v₁'} (h : F.edge = G.edge) :
    IsGapConnective n F ↔ IsGapConnective n G := by
  obtain rfl : v₀ = v₀' := by rw [← F.src_eq, h, G.src_eq]
  obtain rfl : v₁ = v₁' := by rw [← F.tgt_eq, h, G.tgt_eq]
  rw [Edge.ext h]

/-- `IsGapConnective` is invariant under pre- and post-composition with equivalences in
`Fun(Δ¹, C)`. -/
theorem isGapConnective_of_commSq [C.Quasicategory] {n : WithBot (WithTop ℕ)}
    {v₀ v₁ v₀' v₁' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {F : Edge v₀ v₁} {G : Edge v₀' v₁'}
    (i₀ : HomotopyCategory.mk v₀ ≅ HomotopyCategory.mk v₀')
    (i₁ : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₁')
    (hcomm : i₀.hom ≫ homMk G = homMk F ≫ i₁.hom)
    (hF : IsGapConnective n F) : IsGapConnective n G := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨w, Γ, K, hcomp, hK, hΓ₁, hΓ₀⟩ := hF
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : Edge v₀' w, homMk Γ' = i₀.inv ≫ homMk Γ :=
    exists_edge_of_homotopyCategory_hom (i₀.inv ≫ homMk Γ)
  obtain ⟨K', hK'⟩ : ∃ K' : Edge w v₁', homMk K' = homMk K ≫ i₁.hom :=
    exists_edge_of_homotopyCategory_hom (homMk K ≫ i₁.hom)
  have hcomp' : homMk Γ' ≫ homMk K' = homMk G := by
    rw [hΓ', hK', Category.assoc, ← Category.assoc (homMk Γ), hcomp, ← hcomm, Iso.inv_hom_id_assoc]
  have hK'cart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm K'.edge) := by
    obtain ⟨I₁, hI₁⟩ : ∃ I₁ : Edge v₁ v₁', homMk I₁ = i₁.hom :=
      exists_edge_of_homotopyCategory_hom i₁.hom
    have hI₁cart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm I₁.edge) := by
      have hi : IsIso (homMk I₁) := hI₁.symm ▸ inferInstance
      exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) I₁).1 hi).1
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq (e := K) (f := I₁) (g := K')
      (by rw [hI₁, hK'])
    have hkey := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
      (SSet.yonedaEquiv.symm t.simplex) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact hI₁cart)).1
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]; exact hK)
    rwa [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁] at hkey
  have hΓ'₁ : IsIso (homMk (Γ'.map (arrowEndpoint C 1))) := by
    have h := congrArg (mapHomotopyCategory (arrowEndpoint C 1)).map hΓ'
    rw [Functor.map_comp] at h
    change homMk (Γ'.map (arrowEndpoint C 1)) =
      (mapHomotopyCategory (arrowEndpoint C 1)).map i₀.inv ≫
        homMk (Γ.map (arrowEndpoint C 1)) at h
    have hi : IsIso ((mapHomotopyCategory (arrowEndpoint C 1)).map i₀.inv) :=
      Functor.map_isIso _ i₀.inv
    rw [h]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi hΓ₁
  have hΓ'₀ : IsNConnective n (Γ'.map (arrowEndpoint C 0)) := by
    let j₀ : HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v₀) ≅
        HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v₀') :=
      (mapHomotopyCategory (arrowEndpoint C 0)).mapIso i₀
    have h : homMk (Γ'.map (arrowEndpoint C 0)) = j₀.inv ≫ homMk (Γ.map (arrowEndpoint C 0)) := by
      have h' := congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hΓ'
      rw [Functor.map_comp] at h'
      exact h'
    have hsq : homMk (Γ.map (arrowEndpoint C 0)) ≫ (Iso.refl _).hom =
        j₀.hom ≫ homMk (Γ'.map (arrowEndpoint C 0)) := by
      rw [Iso.refl_hom, Category.comp_id, h, j₀.hom_inv_id_assoc]
    exact (isNConnective_iff_of_commSq j₀ (Iso.refl _) hsq n).1 hΓ₀
  exact ⟨w, Γ', K', hcomp', hK'cart, hΓ'₁, hΓ'₀⟩

/-- **Outer-horn comparison for Cartesian factorizations.** Let `p : E ⟶ S` be a map and let
`α, τ, τ' : Δ² ⟶ E` be three 2-simplices such that `δ₀ α = δ₀ τ` is `p`-Cartesian,
`δ₁ α = δ₀ τ'`, `δ₁ τ = δ₁ τ'`, `α ≫ p = τ ≫ p`, and `τ' ≫ p = σ₀ ≫ (δ₁ τ ≫ p)`.
Then `(δ₂ τ') ≫ (δ₂ α) = δ₂ τ` in `Ho(E)`. -/
private theorem homMk_comp_eq_of_isCartesianEdge_horn33 {E S : SSet.{u}} (p : E ⟶ S)
    {v₀ w' w v₁ : E _⦋0⦌}
    {I : Edge w' w} {K : Edge w v₁} {K' : Edge w' v₁} {Γ : Edge v₀ w} {Γ' : Edge v₀ w'}
    {F : Edge v₀ v₁}
    (hK : IsCartesianEdge p (SSet.yonedaEquiv.symm K.edge))
    (α τ τ' : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ (2 : Fin 3) ≫ α = SSet.yonedaEquiv.symm I.edge)
    (hα₀ : stdSimplex.δ (0 : Fin 3) ≫ α = SSet.yonedaEquiv.symm K.edge)
    (hα₁ : stdSimplex.δ (1 : Fin 3) ≫ α = SSet.yonedaEquiv.symm K'.edge)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm Γ.edge)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm K.edge)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm F.edge)
    (hτ'₂ : stdSimplex.δ (2 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm Γ'.edge)
    (hτ'₀ : stdSimplex.δ (0 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm K'.edge)
    (hτ'₁ : stdSimplex.δ (1 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm F.edge)
    (hbase₁ : α ≫ p = τ ≫ p)
    (hbase₂ : τ' ≫ p = stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm F.edge ≫ p)) :
    homMk Γ' ≫ homMk I = homMk Γ := by
  let G (j : Fin 4) (_ : j ≠ 3) : (Δ[2] : SSet.{u}) ⟶ E :=
    if j = 0 then α else if j = 1 then τ else τ'
  have hG : horn.IsCompatible (i := (3 : Fin 4)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide)
    · exact hα₀.trans hτ₀.symm
    · exact hα₁.trans hτ'₀.symm
    · exact hτ₁.trans hτ'₁.symm
  have hd (j : Fin 4) (hj : j ≠ 3) : horn.ι 3 j hj ≫ hG.desc = G j hj := hG.ι_desc j hj
  have hαδ : α ≫ p = stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp, hbase₁]
  have hτδ : τ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp]
  have hτ'δ : τ' ≫ p = stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc, ← Category.assoc (stdSimplex.δ 1), hτ₁, hbase₂]
  have sq : CommSq hG.desc (horn 3 (3 : Fin 4)).ι p (stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p)) := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hd, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact hαδ
    · exact hτδ
    · exact hτ'δ
    · exact absurd rfl hj⟩
  obtain ⟨L, hL⟩ : ∃ L : (Δ[3] : SSet.{u}) ⟶ E, (horn 3 (3 : Fin 4)).ι ≫ L = hG.desc := by
    obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hK 1 sq (by
      rw [lastOuterHornFinalEdge_one_eq, Category.assoc, hd]
      exact hα₀)).exists_lift
    exact ⟨l.l, l.fac_left⟩
  have hl (j : Fin 4) (hj : j ≠ 3) : stdSimplex.δ j ≫ L = G j hj := by
    rw [← horn.ι_ι (3 : Fin 4) j hj, Category.assoc, hL, hd]
  let θ : (Δ[2] : SSet.{u}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ L
  have hδ {i j : Fin 3} (hij : i ≤ j) (hj : i.castSucc ≠ 3) :
      stdSimplex.δ i ≫ stdSimplex.δ j.succ ≫ L = stdSimplex.δ j ≫ G i.castSucc hj := by
    rw [← hl _ hj, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L) (CosimplicialObject.δ_comp_δ stdSimplex hij)
  have hθ₀ : stdSimplex.δ (0 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm I.edge :=
    (hδ (i := 0) (j := 2) (by decide) (by decide)).trans hα₂
  have hθ₁ : stdSimplex.δ (1 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm Γ.edge :=
    (hδ (i := 1) (j := 2) (by decide) (by decide)).trans hτ₂
  have hθ₂ : stdSimplex.δ (2 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm Γ'.edge :=
    (hδ (i := 2) (j := 2) (by decide) (by decide)).trans hτ'₂
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv θ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₂, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₁, Equiv.apply_symm_apply]))

/-- **Independence of Cartesian factorization.** If `F : v₀ ⟶ v₁` is `n`-gap-connective and
`τ' : Δ² ⟶ Fun(Δ¹, C)` is any strict Cartesian factorization of `F` over `σ₀ ≫ (F ≫ ev₁)`, then
`(δ₂ τ') ≫ ev₀` is `n`-connective. -/
theorem isNConnective_of_isGapConnective_strict_triangle [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {n : WithBot (WithTop ℕ)}
    {v₀ v₁ w' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {F : Edge v₀ v₁} {Γ' : Edge v₀ w'} {K' : Edge w' v₁}
    (hF : IsGapConnective n F)
    (hK' : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm K'.edge))
    (τ' : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hτ'₂ : stdSimplex.δ (2 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm Γ'.edge)
    (hτ'₀ : stdSimplex.δ (0 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm K'.edge)
    (hτ'₁ : stdSimplex.δ (1 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm F.edge)
    (hτ'p : τ' ≫ arrowEndpoint C 1 =
      stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1)) :
    IsNConnective n (Γ'.map (arrowEndpoint C 0)) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨w, Γ, K, hcomp, hKcart, hΓ₁, hΓ₀⟩ := hF
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hcomp
  let τ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := SSet.yonedaEquiv.symm cs.simplex
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm Γ.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₂]
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm K.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₀]
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm F.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₁]
  obtain ⟨iMap, hi₀, hiproj, hIcart⟩ := hC.2
    (SSet.yonedaEquiv.symm (Γ.map (arrowEndpoint C 1)).edge) (SSet.const w)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero])
  let w_s : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ iMap)
  let I : Edge w_s w := Edge.mk (SSet.yonedaEquiv iMap)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hi₀, SSet.yonedaEquiv_const])
  have hIeq : SSet.yonedaEquiv.symm I.edge = iMap := Equiv.symm_apply_apply _ _
  have hIcart' : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm I.edge) :=
    hIeq.symm ▸ hIcart
  have hI_ev1 : (I.map (arrowEndpoint C 1)).edge = (Γ.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm ((arrowEndpoint C 1).app (op ⦋1⦌) I.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, hIeq, hiproj]
  have hI_iso : IsIso (homMk I) := (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ I).2
    ⟨hIcart', isIso_homMk_of_edge_eq (Γ.map (arrowEndpoint C 1)) (I.map (arrowEndpoint C 1))
      hI_ev1.symm hΓ₁⟩
  obtain ⟨α, hα₂, hα₀, hαp⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm I.edge) (g := SSet.yonedaEquiv.symm K.edge)
    (by rw [I.δ_zero_yonedaEquiv_symm, K.δ_one_yonedaEquiv_symm])
    (τ ≫ arrowEndpoint C 1)
    (by rw [← Category.assoc, hτ₂, hIeq, hiproj, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [← Category.assoc, hτ₀])
  let K_s : Edge w_s v₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ α))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hα₂, I.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hα₀, K.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hα₁ : stdSimplex.δ (1 : Fin 3) ≫ α = SSet.yonedaEquiv.symm K_s.edge :=
    (Equiv.symm_apply_apply _ _).symm
  have hKs_cart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm K_s.edge) := by
    have hkey := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) α
      (hα₀.symm ▸ hKcart)).1 (hα₂.symm ▸ hIcart')
    rwa [hα₁] at hkey
  have hKs_ev1 : SSet.yonedaEquiv.symm K_s.edge ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1 := by
    rw [← hα₁, Category.assoc, hαp, ← Category.assoc, hτ₁]
  obtain ⟨τ_s, hτs₀, hτs₁, hτsp⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hKs_cart
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, K_s.δ_zero_yonedaEquiv_symm]) hKs_ev1
  let Γ_s : Edge v₀ w_s := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ_s))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hτs₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hτs₀, K_s.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hτs₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_s = SSet.yonedaEquiv.symm Γ_s.edge :=
    (Equiv.symm_apply_apply _ _).symm
  have h1 : homMk Γ_s ≫ homMk I = homMk Γ :=
    homMk_comp_eq_of_isCartesianEdge_horn33 (arrowEndpoint C 1) hKcart α τ τ_s
      hα₂ hα₀ hα₁ hτ₂ hτ₀ hτ₁ hτs₂ hτs₀ hτs₁ hαp hτsp
  have hK'_ev1 : SSet.yonedaEquiv.symm K'.edge ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1 := by
    rw [← hτ'₀, Category.assoc, hτ'p, ← Category.assoc, stdSimplex_δ_zero_comp_σ_zero,
      Category.id_comp]
  obtain ⟨β, hβ₀, hβ₁, hβp⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hK'
    (e := SSet.yonedaEquiv.symm K_s.edge)
    (by rw [K_s.δ_zero_yonedaEquiv_symm, K'.δ_zero_yonedaEquiv_symm])
    (hK'_ev1.trans hKs_ev1.symm)
  let J : Edge w_s w' := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ β))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hβ₁, K_s.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hβ₀, K'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hβ₂ : stdSimplex.δ (2 : Fin 3) ≫ β = SSet.yonedaEquiv.symm J.edge :=
    (Equiv.symm_apply_apply _ _).symm
  have hJ_cart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm J.edge) := by
    have hkey := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) β
      (hβ₀.symm ▸ hK')).2 (hβ₁.symm ▸ hKs_cart)
    rwa [hβ₂] at hkey
  have hJ_iso : IsIso (homMk J) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ J).2 ⟨hJ_cart, ?_⟩
    refine isIso_homMk_of_edge_eq _ _ ?_
      (isEquivalenceEdge_comp_const (stdSimplex.σ 0)
        (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm K_s.edge ≫ arrowEndpoint C 1))
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ 2 ≫ β) (arrowEndpoint C 1))
    rw [Edge.mk'_edge, Category.assoc, hβp, ← Category.assoc (stdSimplex.δ 2),
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have h2 : homMk Γ_s ≫ homMk J = homMk Γ' :=
    homMk_comp_eq_of_isCartesianEdge_horn33 (arrowEndpoint C 1) hK' β τ' τ_s
      hβ₂ hβ₀ hβ₁ hτ'₂ hτ'₀ hτ'₁ hτs₂ hτs₀ hτs₁
      (by rw [hβp, hKs_ev1, hτ'p]) hτsp
  have h1' : homMk (Γ_s.map (arrowEndpoint C 0)) ≫ homMk (I.map (arrowEndpoint C 0)) =
      homMk (Γ.map (arrowEndpoint C 0)) :=
    ((mapHomotopyCategory (arrowEndpoint C 0)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map h1)
  have h2' : homMk (Γ_s.map (arrowEndpoint C 0)) ≫ homMk (J.map (arrowEndpoint C 0)) =
      homMk (Γ'.map (arrowEndpoint C 0)) :=
    ((mapHomotopyCategory (arrowEndpoint C 0)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map h2)
  have hI0 : IsIso (homMk (I.map (arrowEndpoint C 0))) :=
    Functor.map_isIso (mapHomotopyCategory (arrowEndpoint C 0)) (homMk I)
  have hJ0 : IsIso (homMk (J.map (arrowEndpoint C 0))) :=
    Functor.map_isIso (mapHomotopyCategory (arrowEndpoint C 0)) (homMk J)
  have hΓs0 : IsNConnective n (Γ_s.map (arrowEndpoint C 0)) :=
    (isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (I.map (arrowEndpoint C 0))))
      (by simp [h1']) n).2 hΓ₀
  exact (isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (J.map (arrowEndpoint C 0))))
    (by simp [h2']) n).1 hΓs0

/-- **Gap connectivity from arrow connectivity.** If the source arrow of a square `F` is
`m`-connective and the target arrow is `(m + 1)`-connective, then `F` is `m`-gap-connective. -/
theorem ConnectivityAmbient.isGapConnective_of_isNConnective_succ (hC : ConnectivityAmbient C)
    {m : ℕ} {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v₀ v₁)
    (h₀ : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge v₀))
    (h₁ : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge v₁)) :
    IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) F := by
  let := hC.quasicategory
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨k, hk₀, hkproj, hKcart⟩ := hC.isCartesianFibration.2
    (SSet.yonedaEquiv.symm (F.map (arrowEndpoint C 1)).edge) (SSet.const v₁)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero])
  let w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ k)
  let K : Edge w v₁ := Edge.mk (SSet.yonedaEquiv k)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hk₀, SSet.yonedaEquiv_const])
  have hKeq : SSet.yonedaEquiv.symm K.edge = k := Equiv.symm_apply_apply _ _
  have hKcart' : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm K.edge) :=
    hKeq.symm ▸ hKcart
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hKcart'
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, K.δ_zero_yonedaEquiv_symm])
    (by rw [hKeq, hkproj, SSet.yonedaEquiv_symm_comp]; rfl)
  let Γ : Edge v₀ w := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hτ₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hτ₀, K.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hcomp : homMk Γ ≫ homMk K = homMk F :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁, Equiv.apply_symm_apply]))
  have hΓ₁ : IsIso (homMk (Γ.map (arrowEndpoint C 1))) := by
    refine isIso_homMk_of_edge_eq _ _ ?_
      (isEquivalenceEdge_comp_const (stdSimplex.σ 0)
        (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1))
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ 2 ≫ τ) (arrowEndpoint C 1))
    rw [Edge.mk'_edge, Category.assoc, hτp, ← Category.assoc (stdSimplex.δ 2),
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hpbK : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm K.edge)) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hKcart'
  have hw : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge w) :=
    hC.isNConnective_of_isPullbackSquare hpbK (isSquareWithSides_uncurry_edge K) h₁
  have hsqΓ : homMk (Γ.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w) =
      homMk (arrowVertexEdge v₀) ≫ homMk (Γ.map (arrowEndpoint C 1)) :=
    (isSquareWithSides_uncurry_edge Γ).homMk_comp_eq.symm
  obtain ⟨compEdge, hcompEdge⟩ : ∃ e : Edge ((arrowEndpoint C 0).app (op ⦋0⦌) v₀)
      ((arrowEndpoint C 1).app (op ⦋0⦌) w),
      homMk e = homMk (arrowVertexEdge v₀) ≫ homMk (Γ.map (arrowEndpoint C 1)) :=
    exists_edge_of_homotopyCategory_hom
      (homMk (arrowVertexEdge v₀) ≫ homMk (Γ.map (arrowEndpoint C 1)))
  have hcompConn : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) compEdge :=
    (isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (Γ.map (arrowEndpoint C 1))))
      (by simp [hcompEdge]) _).1 h₀
  have hΓ₀ : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (Γ.map (arrowEndpoint C 0)) :=
    hC.isNConnective_of_comp_of_succ (hsqΓ.trans hcompEdge.symm) hw hcompConn
  exact ⟨w, Γ, K, hcomp, hKcart', hΓ₁, hΓ₀⟩

/-- **Source connectivity from gap connectivity.** If a square `F : v₀ ⟶ v₁` is `n`-gap-connective
and its target arrow `v₁` is `n`-connective, then its source arrow `v₀` is `n`-connective. -/
theorem ConnectivityAmbient.isNConnective_source_of_isGapConnective (hC : ConnectivityAmbient C)
    {n : WithBot (WithTop ℕ)} {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {F : Edge v₀ v₁}
    (hF : IsGapConnective n F) (h₁ : IsNConnective n (arrowVertexEdge v₁)) :
    IsNConnective n (arrowVertexEdge v₀) := by
  let := hC.quasicategory
  obtain ⟨w, Γ, K, -, hKcart, hΓ₁, hΓ₀⟩ := hF
  have hpbK : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm K.edge)) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hKcart
  have hw : IsNConnective n (arrowVertexEdge w) :=
    hC.isNConnective_of_isPullbackSquare hpbK (isSquareWithSides_uncurry_edge K) h₁
  have hsqΓ : homMk (Γ.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w) =
      homMk (arrowVertexEdge v₀) ≫ homMk (Γ.map (arrowEndpoint C 1)) :=
    (isSquareWithSides_uncurry_edge Γ).homMk_comp_eq.symm
  obtain ⟨compEdge, hcompEdge⟩ : ∃ e : Edge ((arrowEndpoint C 0).app (op ⦋0⦌) v₀)
      ((arrowEndpoint C 1).app (op ⦋0⦌) w),
      homMk e = homMk (Γ.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w) :=
    exists_edge_of_homotopyCategory_hom
      (homMk (Γ.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w))
  have hcompConn : IsNConnective n compEdge := hC.isNConnective_comp hcompEdge.symm hΓ₀ hw
  exact (isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (Γ.map (arrowEndpoint C 1))))
    (by simp [← hsqΓ, hcompEdge]) n).2 hcompConn

/-- **Pullbacks in `Fun(Δ¹, C)` preserve Cartesian edges.** Let `s : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, C)` be a
pullback square in `Fun(Δ¹, C)`. If its right vertical edge is Cartesian for target evaluation,
then so is its left vertical edge. -/
theorem isCartesianEdge_left_of_isPullbackSquare_arrow [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hs : IsPullbackSquare s)
    (hright : IsCartesianEdge (arrowEndpoint C 1)
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s)) :
    IsCartesianEdge (arrowEndpoint C 1)
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s) := by
  have heval (i : Fin 2) : IsPullbackSquare (s ≫ arrowEndpoint C i) :=
    SliceClassification.isPullbackSquare_evaluation hC hs (stdSimplex.obj₀Equiv.symm i)
  let s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry (lift (snd _ _ ≫ snd _ _) (lift (snd _ _ ≫ fst _ _) (fst _ _)) ≫ uncurry s)
  have hs'eval (b : Fin 2) :
      s' ≫ arrowEndpoint C b =
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
          uncurry (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s) := by
    rw [← curry_uncurry s', LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_curry, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ uncurry s) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint])
  have hs'side (t : Fin 2) :
      uncurry (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ s') =
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (s ≫ arrowEndpoint C t) := by
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
      ← curry_uncurry s, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ uncurry s) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint])
  have h1 : IsPullbackSquare (s' ≫ arrowEndpoint C 1) := by
    rw [hs'eval 1, isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact hright
  have hside (t : Fin 2) : IsCartesianEdge (arrowEndpoint C 1)
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ s') := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, hs'side t, isPullbackSquare_swap]
    exact heval t
  have h0 := isPullbackSquare_source_of_isCartesianEdge_sides hside h1
  rw [hs'eval 0, isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare] at h0
  exact h0

/-- **Pullbacks in `Fun(Δ¹, C)` preserve gap connectivity.** Let `S_sq : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, C)` be a
pullback square in `Fun(Δ¹, C)` with left side `F₁` and right side `G₂`. If `G₂` is
`n`-gap-connective, then so is `F₁`. -/
theorem ConnectivityAmbient.isGapConnective_left_of_isPullbackSquare (hC : ConnectivityAmbient C)
    {n : WithBot (WithTop ℕ)}
    {S_sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hS_sq : IsPullbackSquare S_sq)
    {p' p₁ p₂ p₀ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {F₁ : Edge p' p₁} {F₂ : Edge p' p₂} {G₁ : Edge p₁ p₀} {G₂ : Edge p₂ p₀}
    (hsq : IsSquareWithSides S_sq F₁ F₂ G₁ G₂) (hG₂ : IsGapConnective n G₂) :
    IsGapConnective n F₁ := by
  let := hC.quasicategory
  let D := (ihom (Δ[1] : SSet.{u})).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ C
  have hD : IsCartesianFibration (arrowEndpoint D 1) :=
    SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hC.isCartesianFibration (Δ[1] : SSet.{u})
  obtain ⟨q₂, Γ₂, C₂, hcomp₂, hC₂cart, hΓ₂₁, hΓ₂₀⟩ := hG₂
  obtain ⟨q₁, C₁, H, Sbot, hSbot, hSbot_sq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hD G₁ C₂
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hcomp₂
  let T : (Δ[2] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm cs.simplex
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ Sbot := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₀, hSbot_sq.right]; rfl
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ S_sq := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₁, hsq.right]; rfl
  have hCol : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S_sq =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Sbot := by
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_sq =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Sbot
    rw [← hsq.bottom, ← hSbot_sq.bottom]
  obtain ⟨P, hPright, hPouter, hPι₁, hPleft_iff⟩ :=
    exists_pullbackPrism_of_triangle S_sq Sbot T hSbot hCol hT₀ hT₁
  have hStop : IsPullbackSquare (leftSquareInclusion ≫ P) := hPleft_iff.2 hS_sq
  let τL : (Δ[2] : SSet.{u}) ⟶ D := SSet.ι₀ ≫ P
  have hτL₀ : stdSimplex.δ (0 : Fin 3) ≫ τL = SSet.yonedaEquiv.symm C₁.edge := by
    rw [hSbot_sq.left, ← hPright]
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₀ ≫ P =
      SSet.ι₀ ≫ (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by apply CartesianMonoidalCategory.hom_ext <;> simp)
  have hτL₁ : stdSimplex.δ (1 : Fin 3) ≫ τL = SSet.yonedaEquiv.symm F₁.edge := by
    rw [hsq.left, ← hPouter]
    change stdSimplex.δ (1 : Fin 3) ≫ SSet.ι₀ ≫ P =
      SSet.ι₀ ≫ (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by apply CartesianMonoidalCategory.hom_ext <;> simp)
  let Γ₁ : Edge p' q₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τL))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hτL₁, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hτL₀, C₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hcomp₁ : homMk Γ₁ ≫ homMk C₁ = homMk F₁ :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τL)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτL₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτL₁, Equiv.apply_symm_apply]))
  have hC₁cart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm C₁.edge) := by
    rw [hSbot_sq.left]
    exact isCartesianEdge_left_of_isPullbackSquare_arrow hC.isCartesianFibration hSbot
      (by rw [← hSbot_sq.right]; exact hC₂cart)
  have hStop_left : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      leftSquareInclusion ≫ P = SSet.yonedaEquiv.symm Γ₁.edge := by
    change SSet.ι₀ ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₀ ≫ P))
    rw [Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by apply CartesianMonoidalCategory.hom_ext <;> simp)
  have hStop_right : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      leftSquareInclusion ≫ P = SSet.yonedaEquiv.symm Γ₂.edge := by
    rw [← cs.d₂, ← stdSimplex.δ_comp_yonedaEquiv_symm]
    change SSet.ι₁ ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P =
      stdSimplex.δ (2 : Fin 3) ≫ T
    rw [← hPι₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by apply CartesianMonoidalCategory.hom_ext <;> simp)
  have hStop_top : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      leftSquareInclusion ≫ P = SSet.yonedaEquiv.symm F₂.edge := by
    rw [hsq.top, ← hPouter]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp)
  have hStop_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      leftSquareInclusion ≫ P = SSet.yonedaEquiv.symm H.edge := by
    rw [hSbot_sq.top, ← hPright]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ P
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp)
  have hStop_sq : IsSquareWithSides (leftSquareInclusion ≫ P) Γ₁ F₂ H Γ₂ :=
    ⟨hStop_left.symm, hStop_top.symm, hStop_bot.symm, hStop_right.symm⟩
  have hStop_eval (i : Fin 2) : IsPullbackSquare ((leftSquareInclusion ≫ P) ≫ arrowEndpoint C i) :=
    SliceClassification.isPullbackSquare_evaluation hC.isCartesianFibration hStop
      (stdSimplex.obj₀Equiv.symm i)
  have hΓ₁₁ : IsIso (homMk (Γ₁.map (arrowEndpoint C 1))) := by
    have htr := isTruncatedMorphism_left_of_isPullbackSquare (hStop_eval 1)
      (hStop_sq.comp (arrowEndpoint C 1))
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 hΓ₂₁)
    exact (isTruncatedMorphism_neg_two_iff_isIso _).1 htr
  have hΓ₁₀ : IsNConnective n (Γ₁.map (arrowEndpoint C 0)) :=
    hC.isNConnective_of_isPullbackSquare (hStop_eval 0) (hStop_sq.comp (arrowEndpoint C 0)) hΓ₂₀
  exact ⟨q₁, Γ₁, C₁, hcomp₁, hC₁cart, hΓ₁₁, hΓ₁₀⟩

end GapConnectivity

/-! ### Symmetry of gap connectivity via products in the slice over the lower-right corner -/

section GapSymmetry

variable {C : SSet.{u}}

/-- Build a 2-simplex in `simplicialOvercategory (SSet.const d)` from a 3-simplex `σ : Δ³ ⟶ C`
whose last vertex is `d`. -/
private def sliceSimplex2OfSimplex3 {d : C _⦋0⦌} (σ : (Δ[3] : SSet.{u}) ⟶ C)
    (hd : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u}) ⟶ Δ[3]) ≫ σ =
      SSet.const d) :
    (Δ[2] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
  (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[2]).symm
    ⟨(simplicialJoinStdIso.{u} 2 0).hom ≫ σ, by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      exact (congrArg (· ≫ σ) (by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)).trans hd⟩

private theorem sliceSimplex2OfSimplex3_δ {d : C _⦋0⦌} (σ : (Δ[3] : SSet.{u}) ⟶ C)
    (hd : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u}) ⟶ Δ[3]) ≫ σ =
      SSet.const d) (i : Fin 3) :
    (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]
      (stdSimplex.δ i ≫ sliceSimplex2OfSimplex3 σ hd)).val =
      (simplicialJoinStdIso.{u} 1 0).hom ≫ stdSimplex.δ i.castSucc ≫ σ := by
  rw [sliceSimplex2OfSimplex3, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
    ← Category.assoc]
  have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hStd
  have hten : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hten] at hStd
  exact (congrArg (· ≫ σ) hStd).trans (Category.assoc _ _ _)

private theorem sliceEdge_of_triangle_eq {d : C _⦋0⦌}
    (t : (Δ[2] : SSet.{u}) ⟶ C)
    (htd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t =
      SSet.const d) :
    ((simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
      ⟨(simplicialJoinStdIso.{u} 1 0).hom ≫ t, by
        rw [← Category.assoc, simplicialJoinStdIso_inr]
        exact (congrArg (· ≫ t) (by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)).trans
            htd⟩) ≫ simplicialOvercategoryProjection _ = stdSimplex.δ (2 : Fin 3) ≫ t := by
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc]
  exact congrArg (· ≫ t) (LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base 1)

private def orderHom4 {n : ℕ} (x₀ x₁ x₂ x₃ : Fin (n + 1))
    (h₀₁ : x₀ ≤ x₁) (h₁₂ : x₁ ≤ x₂) (h₂₃ : x₂ ≤ x₃) : Fin 4 →o Fin (n + 1) :=
  ⟨fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then x₂ else x₃, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact h₀₁
    · exact h₀₁.trans h₁₂
    · exact (h₀₁.trans h₁₂).trans h₂₃
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact h₁₂
    · exact h₁₂.trans h₂₃
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact h₂₃
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl⟩

private lemma stdSimplex_map_ext {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ i : Fin (m + 1), f.toOrderHom i = g.toOrderHom i) :
    (stdSimplex.map f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) = stdSimplex.map g := by
  have hf : f = g := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  rw [hf]

private lemma stdSimplex_δ_eq {n : ℕ} (i : Fin (n + 2)) :
    (stdSimplex.δ i : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]) = stdSimplex.map (SimplexCategory.δ i) :=
  rfl

private lemma stdSimplex_id_one :
    (𝟙 (Δ[1] : SSet.{u})) = stdSimplex.map (𝟙 ⦋1⦌) :=
  (stdSimplex.map_id ⦋1⦌).symm

private lemma stdSimplex_id_two :
    (𝟙 (Δ[2] : SSet.{u})) = stdSimplex.map (𝟙 ⦋2⦌) :=
  (stdSimplex.map_id ⦋2⦌).symm

private lemma stdSimplex_const_eq_map {m n : ℕ} (k : Fin (n + 1)) :
    (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[m] : SSet.{u}) ⟶ Δ[n]) =
      stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋n⦌ k) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; rfl

/-- Monotone map `Δ³ ⟶ Δ¹ ⊗ Δ²` specified by four vertices. -/
private def prodMap3 (p₀ p₁ p₂ p₃ : Fin 2 × Fin 3)
    (h₀₁ : p₀.1 ≤ p₁.1 ∧ p₀.2 ≤ p₁.2) (h₁₂ : p₁.1 ≤ p₂.1 ∧ p₁.2 ≤ p₂.2)
    (h₂₃ : p₂.1 ≤ p₃.1 ∧ p₂.2 ≤ p₃.2) :
    (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk (orderHom4 p₀.1 p₁.1 p₂.1 p₃.1 h₀₁.1 h₁₂.1 h₂₃.1)))
    (stdSimplex.map (SimplexCategory.Hom.mk (orderHom4 p₀.2 p₁.2 p₂.2 p₃.2 h₀₁.2 h₁₂.2 h₂₃.2)))

private lemma prodMap3_fst (p₀ p₁ p₂ p₃ : Fin 2 × Fin 3)
    (h₀₁ : p₀.1 ≤ p₁.1 ∧ p₀.2 ≤ p₁.2) (h₁₂ : p₁.1 ≤ p₂.1 ∧ p₁.2 ≤ p₂.2)
    (h₂₃ : p₂.1 ≤ p₃.1 ∧ p₂.2 ≤ p₃.2) :
    prodMap3.{u} p₀ p₁ p₂ p₃ h₀₁ h₁₂ h₂₃ ≫ fst _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk (orderHom4 p₀.1 p₁.1 p₂.1 p₃.1 h₀₁.1 h₁₂.1 h₂₃.1)) :=
  lift_fst _ _

private lemma prodMap3_snd (p₀ p₁ p₂ p₃ : Fin 2 × Fin 3)
    (h₀₁ : p₀.1 ≤ p₁.1 ∧ p₀.2 ≤ p₁.2) (h₁₂ : p₁.1 ≤ p₂.1 ∧ p₁.2 ≤ p₂.2)
    (h₂₃ : p₂.1 ≤ p₃.1 ∧ p₂.2 ≤ p₃.2) :
    prodMap3.{u} p₀ p₁ p₂ p₃ h₀₁ h₁₂ h₂₃ ≫ snd _ _ =
      stdSimplex.map (SimplexCategory.Hom.mk (orderHom4 p₀.2 p₁.2 p₂.2 p₃.2 h₀₁.2 h₁₂.2 h₂₃.2)) :=
  lift_snd _ _

private def prismMap1 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) :=
  prodMap3 (0, 0) (0, 1) (0, 2) (1, 2) (by decide) (by decide) (by decide)

private def prismMap2 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) :=
  prodMap3 (0, 0) (0, 1) (1, 1) (1, 2) (by decide) (by decide) (by decide)

private def prismMap3 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) :=
  prodMap3 (0, 0) (1, 0) (1, 1) (1, 2) (by decide) (by decide) (by decide)

private lemma prismMap_d2_eq :
    stdSimplex.δ (2 : Fin 4) ≫ prismMap2.{u} = stdSimplex.δ (2 : Fin 4) ≫ prismMap1.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap2, prodMap3_fst, Category.assoc, prismMap1, prodMap3_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap2, prodMap3_snd, Category.assoc, prismMap1, prodMap3_snd,
      stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap1_d1_d2 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ prismMap1.{u} =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_fst, Category.assoc, whiskerLeft_fst,
      lift_fst, stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp,
      stdSimplex_id_one]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_snd, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp, stdSimplex_δ_eq, stdSimplex_δ_eq,
      ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap1_d0_d2 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ prismMap1.{u} =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_fst, Category.assoc, whiskerLeft_fst,
      lift_fst, stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp,
      stdSimplex_id_one]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_snd, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp, stdSimplex_δ_eq, stdSimplex_δ_eq,
      ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap1_d2_d2 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ prismMap1.{u} =
      stdSimplex.δ (2 : Fin 3) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[2] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_fst, Category.assoc, lift_fst,
      stdSimplex_δ_eq, stdSimplex_δ_eq, stdSimplex_const_eq_map,
      ← stdSimplex.map_comp, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, Category.assoc, prismMap1, prodMap3_snd, Category.assoc, lift_snd,
      Category.comp_id, stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp,
      ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap1_d0 :
    stdSimplex.δ (0 : Fin 4) ≫ prismMap1.{u} =
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫
        ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap1, prodMap3_fst, Category.assoc, whiskerLeft_fst, lift_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap1, prodMap3_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
      stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap1_d1 :
    stdSimplex.δ (1 : Fin 4) ≫ prismMap1.{u} =
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫
        ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap1, prodMap3_fst, Category.assoc, whiskerLeft_fst, lift_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap1, prodMap3_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
      stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap2_d0 :
    stdSimplex.δ (0 : Fin 4) ≫ prismMap2.{u} =
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫
        ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap2, prodMap3_fst, Category.assoc, whiskerLeft_fst, lift_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap2, prodMap3_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
      stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap2_d1_d1 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ prismMap2.{u} =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prismMap2, prodMap3_fst, Category.assoc, whiskerLeft_fst,
      lift_fst, stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp,
      stdSimplex_id_one]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, Category.assoc, prismMap2, prodMap3_snd, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp, stdSimplex_δ_eq, stdSimplex_δ_eq,
      ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap2_d0_d1 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ prismMap2.{u} =
      stdSimplex.δ (0 : Fin 3) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prismMap2, prodMap3_fst, Category.assoc, lift_fst,
      stdSimplex_δ_eq, stdSimplex_δ_eq, stdSimplex_const_eq_map,
      ← stdSimplex.map_comp, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, Category.assoc, prismMap2, prodMap3_snd, Category.assoc, lift_snd,
      Category.comp_id, stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp,
      ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap3_d2 :
    stdSimplex.δ (2 : Fin 4) ≫ prismMap3.{u} =
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫
        ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap3, prodMap3_fst, Category.assoc, whiskerLeft_fst, lift_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap3, prodMap3_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
      stdSimplex_δ_eq, stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap3_d1 :
    stdSimplex.δ (1 : Fin 4) ≫ prismMap3.{u} = stdSimplex.δ (1 : Fin 4) ≫ prismMap2.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap3, prodMap3_fst, Category.assoc, prismMap2, prodMap3_fst,
      stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap3, prodMap3_snd, Category.assoc, prismMap2, prodMap3_snd,
      stdSimplex_δ_eq, ← stdSimplex.map_comp, ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

private lemma prismMap3_d0 :
    stdSimplex.δ (0 : Fin 4) ≫ prismMap3.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prismMap3, prodMap3_fst, lift_fst, stdSimplex_δ_eq, stdSimplex_const_eq_map,
      ← stdSimplex.map_comp]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  · rw [Category.assoc, prismMap3, prodMap3_snd, lift_snd, stdSimplex_δ_eq, ← stdSimplex.map_comp,
      stdSimplex_id_two]
    apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl

/-- Build an edge of `simplicialOvercategory (SSet.const d)` from a 2-simplex `t : Δ² ⟶ C`
whose vertex `2` is `d`. -/
private def sliceEdgeOfTriangle {d : C _⦋0⦌} (t : (Δ[2] : SSet.{u}) ⟶ C)
    (htd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t =
      SSet.const d)
    {a b : C _⦋0⦌} {f : Edge a d} {g : Edge b d}
    (hf : stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm f.edge)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm g.edge) :
    Edge (overcategoryVertex f) (overcategoryVertex g) :=
  let y := (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]).symm
    ⟨(simplicialJoinStdIso.{u} 1 0).hom ≫ t, by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      exact (congrArg (· ≫ t) (by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)).trans
          htd⟩
  have hface (k : Fin 2) {x : C _⦋0⦌} {e : Edge x d}
      (he : stdSimplex.δ k.castSucc ≫ t = SSet.yonedaEquiv.symm e.edge) :
      (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).δ k (SSet.yonedaEquiv y) =
        overcategoryVertex e := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val]
    have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory _).δ k (SSet.yonedaEquiv y)) =
        stdSimplex.δ k ≫ y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hδ, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc]
    have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hStd
    have hten : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌) =
        SimplexCategory.δ k.castSucc := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      fin_cases k <;> fin_cases i <;> rfl
    rw [hten] at hStd
    exact (congrArg (· ≫ t) hStd).trans ((Category.assoc _ _ _).trans (congrArg _ he))
  Edge.mk (SSet.yonedaEquiv y) (hface 1 hf) (hface 0 hg)

private theorem sliceEdgeOfTriangle_proj {d : C _⦋0⦌} (t : (Δ[2] : SSet.{u}) ⟶ C)
    (htd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t =
      SSet.const d)
    {a b : C _⦋0⦌} {f : Edge a d} {g : Edge b d}
    (hf : stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm f.edge)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm g.edge) :
    SSet.yonedaEquiv.symm
        ((sliceEdgeOfTriangle t htd hf hg).map (simplicialOvercategoryProjection _)).edge =
      stdSimplex.δ (2 : Fin 3) ≫ t := by
  change SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection _).app (op ⦋1⦌) _) = _
  rw [← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply]
  exact sliceEdge_of_triangle_eq t htd

private theorem sliceEdgeOfTriangle_id {d c : C _⦋0⦌} (u : Edge c d)
    (hidd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge) = SSet.const d)
    (hid1 : stdSimplex.δ (1 : Fin 3) ≫
      (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge) = SSet.yonedaEquiv.symm u.edge)
    (hid0 : stdSimplex.δ (0 : Fin 3) ≫
      (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge) = SSet.yonedaEquiv.symm u.edge) :
    sliceEdgeOfTriangle (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge) hidd hid1 hid0 =
      Edge.id (overcategoryVertex u) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv _ Δ[1]).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv _ Δ[1] (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hid' : SSet.yonedaEquiv.symm (Edge.id (overcategoryVertex u)).edge =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (overcategoryVertex u) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
  rw [hid', simplicialOvercategoryHomEquiv_naturality, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hStd
  have hten : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) =
      SimplexCategory.σ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  rw [hten] at hStd
  have hStd' : simplicialJoinBifunctor.map (stdSimplex.σ (0 : Fin 1) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso.{u} 0 0).hom =
      (simplicialJoinStdIso.{u} 1 0).hom ≫ stdSimplex.σ (0 : Fin 2) := hStd
  dsimp only
  rw [← Category.assoc, ← Category.assoc, ← hStd']

private theorem homMk_sliceEdgeOfTriangle_comp {d : C _⦋0⦌} (σ : (Δ[3] : SSet.{u}) ⟶ C)
    (hd : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u}) ⟶ Δ[3]) ≫ σ =
      SSet.const d)
    {a b c : C _⦋0⦌} {ad : Edge a d} {bd : Edge b d} {cd : Edge c d}
    (t₂ t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C)
    (ht₂ : stdSimplex.δ (2 : Fin 4) ≫ σ = t₂)
    (ht₀ : stdSimplex.δ (0 : Fin 4) ≫ σ = t₀)
    (ht₁ : stdSimplex.δ (1 : Fin 4) ≫ σ = t₁)
    (ht₂d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t₂ =
      SSet.const d)
    (ht₀d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t₀ =
      SSet.const d)
    (ht₁d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t₁ =
      SSet.const d)
    (h₂₁ : stdSimplex.δ (1 : Fin 3) ≫ t₂ = SSet.yonedaEquiv.symm ad.edge)
    (h₂₀ : stdSimplex.δ (0 : Fin 3) ≫ t₂ = SSet.yonedaEquiv.symm bd.edge)
    (h₀₁ : stdSimplex.δ (1 : Fin 3) ≫ t₀ = SSet.yonedaEquiv.symm bd.edge)
    (h₀₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = SSet.yonedaEquiv.symm cd.edge)
    (h₁₁ : stdSimplex.δ (1 : Fin 3) ≫ t₁ = SSet.yonedaEquiv.symm ad.edge)
    (h₁₀ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = SSet.yonedaEquiv.symm cd.edge) :
    homMk (sliceEdgeOfTriangle t₂ ht₂d h₂₁ h₂₀) ≫ homMk (sliceEdgeOfTriangle t₀ ht₀d h₀₁ h₀₀) =
      homMk (sliceEdgeOfTriangle t₁ ht₁d h₁₁ h₁₀) := by
  let s := sliceSimplex2OfSimplex3 σ hd
  have hface (i : Fin 3) (ti : (Δ[2] : SSet.{u}) ⟶ C) (hti : stdSimplex.δ i.castSucc ≫ σ = ti)
      (htid : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        ti = SSet.const d) {u v : C _⦋0⦌} {fu : Edge u d} {gv : Edge v d}
      (h1 : stdSimplex.δ (1 : Fin 3) ≫ ti = SSet.yonedaEquiv.symm fu.edge)
      (h0 : stdSimplex.δ (0 : Fin 3) ≫ ti = SSet.yonedaEquiv.symm gv.edge) :
      (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).δ i (SSet.yonedaEquiv s) =
        (sliceEdgeOfTriangle ti htid h1 h0).edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv _ Δ[1]).injective
    apply Subtype.ext
    have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory _).δ i (SSet.yonedaEquiv s)) =
        stdSimplex.δ i ≫ s := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hδ, sliceSimplex2OfSimplex3_δ σ hd i, hti]
    change _ = (simplicialOvercategoryHomEquiv _ Δ[1] (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv s)
    (hface 2 t₂ ht₂ ht₂d h₂₁ h₂₀) (hface 0 t₀ ht₀ ht₀d h₀₁ h₀₀) (hface 1 t₁ ht₁ ht₁d h₁₁ h₁₀))

/-- Gap maps from a strict Cartesian factorization in `Fun(Δ¹, C)` compute the product map in
`C_{/d}` relative to the lower and upper triangles of the square. -/
private theorem exists_sliceGapMap_of_cartesian_triangle [C.Quasicategory]
    {s K : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {a b c d P : C _⦋0⦌}
    {l : Edge a c} {t : Edge a b} {u : Edge c d} {r : Edge b d}
    {kl : Edge P c} {kt : Edge P b}
    (hs : IsSquareWithSides s l t u r) (hK : IsSquareWithSides K kl kt u r)
    (τ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = curry K)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = curry s)
    (hτp : τ ≫ arrowEndpoint C 1 = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge)
    {diag_s : Edge a d} (hdiag_s : SSet.yonedaEquiv.symm diag_s.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ s)
    {diag_K : Edge P d} (hdiag_K : SSet.yonedaEquiv.symm diag_K.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ K) :
    let lower_s : (Δ[2] : SSet.{u}) ⟶ C :=
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ s
    let upper_s : (Δ[2] : SSet.{u}) ⟶ C :=
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ s
    let lower_K : (Δ[2] : SSet.{u}) ⟶ C :=
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ K
    let upper_K : (Δ[2] : SSet.{u}) ⟶ C :=
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ K
    ∃ (hld : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
          lower_s = SSet.const d)
      (hud : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
          upper_s = SSet.const d)
      (hlKd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
          lower_K = SSet.const d)
      (huKd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
          upper_K = SSet.const d)
      (h_ls1 : stdSimplex.δ (1 : Fin 3) ≫ lower_s = SSet.yonedaEquiv.symm diag_s.edge)
      (h_ls0 : stdSimplex.δ (0 : Fin 3) ≫ lower_s = SSet.yonedaEquiv.symm u.edge)
      (h_us1 : stdSimplex.δ (1 : Fin 3) ≫ upper_s = SSet.yonedaEquiv.symm diag_s.edge)
      (h_us0 : stdSimplex.δ (0 : Fin 3) ≫ upper_s = SSet.yonedaEquiv.symm r.edge)
      (h_lK1 : stdSimplex.δ (1 : Fin 3) ≫ lower_K = SSet.yonedaEquiv.symm diag_K.edge)
      (h_lK0 : stdSimplex.δ (0 : Fin 3) ≫ lower_K = SSet.yonedaEquiv.symm u.edge)
      (h_uK1 : stdSimplex.δ (1 : Fin 3) ≫ upper_K = SSet.yonedaEquiv.symm diag_K.edge)
      (h_uK0 : stdSimplex.δ (0 : Fin 3) ≫ upper_K = SSet.yonedaEquiv.symm r.edge)
      (γ_d : Edge (overcategoryVertex diag_s) (overcategoryVertex diag_K)),
      SSet.yonedaEquiv.symm (γ_d.map (simplicialOvercategoryProjection _)).edge =
          stdSimplex.δ (2 : Fin 3) ≫ τ ≫ arrowEndpoint C 0 ∧
        homMk γ_d ≫ homMk (sliceEdgeOfTriangle lower_K hlKd h_lK1 h_lK0) =
          homMk (sliceEdgeOfTriangle lower_s hld h_ls1 h_ls0) ∧
        homMk γ_d ≫ homMk (sliceEdgeOfTriangle upper_K huKd h_uK1 h_uK0) =
          homMk (sliceEdgeOfTriangle upper_s hud h_us1 h_us0) := by
  let U : (Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ C := uncurry τ
  have hU₀ : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ U = K := by
    rw [← uncurry_natural_left, hτ₀, uncurry_curry]
  have hU₁ : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ U = s := by
    rw [← uncurry_natural_left, hτ₁, uncurry_curry]
  have hU_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u})) ≫
      U = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge := by
    rw [← hτp, ← curry_uncurry τ, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl
  have hU_top : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[2] : SSet.{u})) ≫
      U = τ ≫ arrowEndpoint C 0 := by
    rw [← curry_uncurry τ, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl
  let lower_s := lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ s
  let upper_s := lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ s
  let lower_K := lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ K
  let upper_K := lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ K
  have h_low1 : stdSimplex.δ (1 : Fin 3) ≫
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  have h_low0 : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_const_eq_map]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  have h_up1 : stdSimplex.δ (1 : Fin 3) ≫
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  have h_up0 : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_id_one]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd, stdSimplex_δ_eq, ← stdSimplex.map_comp,
        stdSimplex_const_eq_map]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
  have h_ls1 : stdSimplex.δ (1 : Fin 3) ≫ lower_s = SSet.yonedaEquiv.symm diag_s.edge := by
    rw [hdiag_s, ← Category.assoc, h_low1]
  have h_ls0 : stdSimplex.δ (0 : Fin 3) ≫ lower_s = SSet.yonedaEquiv.symm u.edge := by
    rw [hs.bottom, ← Category.assoc, h_low0]
  have h_us1 : stdSimplex.δ (1 : Fin 3) ≫ upper_s = SSet.yonedaEquiv.symm diag_s.edge := by
    rw [hdiag_s, ← Category.assoc, h_up1]
  have h_us0 : stdSimplex.δ (0 : Fin 3) ≫ upper_s = SSet.yonedaEquiv.symm r.edge := by
    rw [hs.right, ← Category.assoc, h_up0]
  have h_lK1 : stdSimplex.δ (1 : Fin 3) ≫ lower_K = SSet.yonedaEquiv.symm diag_K.edge := by
    rw [hdiag_K, ← Category.assoc, h_low1]
  have h_lK0 : stdSimplex.δ (0 : Fin 3) ≫ lower_K = SSet.yonedaEquiv.symm u.edge := by
    rw [hK.bottom, ← Category.assoc, h_low0]
  have h_uK1 : stdSimplex.δ (1 : Fin 3) ≫ upper_K = SSet.yonedaEquiv.symm diag_K.edge := by
    rw [hdiag_K, ← Category.assoc, h_up1]
  have h_uK0 : stdSimplex.δ (0 : Fin 3) ≫ upper_K = SSet.yonedaEquiv.symm r.edge := by
    rw [hK.right, ← Category.assoc, h_up0]
  have hpt2 {t' : (Δ[2] : SSet.{u}) ⟶ C} {x : C _⦋0⦌} {e : Edge x d}
      (he : stdSimplex.δ (0 : Fin 3) ≫ t' = SSet.yonedaEquiv.symm e.edge) :
      (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t' =
        SSet.const d := by
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hpt, Category.assoc, he, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hld := hpt2 h_ls0
  have hud := hpt2 h_us0
  have hlKd := hpt2 h_lK0
  have huKd := hpt2 h_uK0
  let σ₁ : (Δ[3] : SSet.{u}) ⟶ C := prismMap1 ≫ U
  let σ₂ : (Δ[3] : SSet.{u}) ⟶ C := prismMap2 ≫ U
  let σ₃ : (Δ[3] : SSet.{u}) ⟶ C := prismMap3 ≫ U
  let tγ : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.δ (2 : Fin 4) ≫ σ₁
  have htγ_eq : stdSimplex.δ (2 : Fin 4) ≫ σ₂ = tγ := by
    dsimp only [tγ, σ₁, σ₂]; rw [← Category.assoc, ← Category.assoc, prismMap_d2_eq]
  have htγ₁ : stdSimplex.δ (1 : Fin 3) ≫ tγ = SSet.yonedaEquiv.symm diag_s.edge := by
    dsimp only [tγ, σ₁]
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 4)), ← Category.assoc (stdSimplex.δ (1 : Fin 3)),
      prismMap1_d1_d2, Category.assoc, hU₁, ← hdiag_s]
  have htγ₀ : stdSimplex.δ (0 : Fin 3) ≫ tγ = SSet.yonedaEquiv.symm diag_K.edge := by
    dsimp only [tγ, σ₁]
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 4)), ← Category.assoc (stdSimplex.δ (0 : Fin 3)),
      prismMap1_d0_d2, Category.assoc, hU₀, ← hdiag_K]
  have htγd := hpt2 htγ₀
  let γ_d : Edge (overcategoryVertex diag_s) (overcategoryVertex diag_K) :=
    sliceEdgeOfTriangle tγ htγd htγ₁ htγ₀
  have hγ_proj : SSet.yonedaEquiv.symm (γ_d.map (simplicialOvercategoryProjection _)).edge =
      stdSimplex.δ (2 : Fin 3) ≫ τ ≫ arrowEndpoint C 0 := by
    rw [sliceEdgeOfTriangle_proj, ← hU_top]
    dsimp only [tγ, σ₁]
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 4)), ← Category.assoc (stdSimplex.δ (2 : Fin 3)),
      prismMap1_d2_d2, Category.assoc]
  have hσ₁_0 : stdSimplex.δ (0 : Fin 4) ≫ σ₁ = upper_K := by
    dsimp only [σ₁, upper_K]
    rw [← hU₀, ← Category.assoc, ← Category.assoc, prismMap1_d0]
  have hσ₁_1 : stdSimplex.δ (1 : Fin 4) ≫ σ₁ = upper_s := by
    dsimp only [σ₁, upper_s]
    rw [← hU₁, ← Category.assoc, ← Category.assoc, prismMap1_d1]
  have hσd {σ' : (Δ[3] : SSet.{u}) ⟶ C} {t0 : (Δ[2] : SSet.{u}) ⟶ C}
      (h0 : stdSimplex.δ (0 : Fin 4) ≫ σ' = t0)
      (ht0d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        t0 = SSet.const d) :
      (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u}) ⟶ Δ[3]) ≫ σ' =
        SSet.const d := by
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u}) ⟶ Δ[3]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ stdSimplex.δ (0 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hpt, Category.assoc, h0, ht0d]
  have hupper : homMk γ_d ≫ homMk (sliceEdgeOfTriangle upper_K huKd h_uK1 h_uK0) =
      homMk (sliceEdgeOfTriangle upper_s hud h_us1 h_us0) :=
    homMk_sliceEdgeOfTriangle_comp σ₁ (hσd hσ₁_0 huKd) tγ upper_K upper_s rfl hσ₁_0 hσ₁_1
      htγd huKd hud htγ₁ htγ₀ h_uK1 h_uK0 h_us1 h_us0
  let lower_s' : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.δ (1 : Fin 4) ≫ σ₂
  have hσ₂_0 : stdSimplex.δ (0 : Fin 4) ≫ σ₂ = lower_K := by
    dsimp only [σ₂, lower_K]
    rw [← hU₀, ← Category.assoc, ← Category.assoc, prismMap2_d0]
  have h_ls'1 : stdSimplex.δ (1 : Fin 3) ≫ lower_s' = SSet.yonedaEquiv.symm diag_s.edge := by
    dsimp only [lower_s', σ₂]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 4)), ← Category.assoc (stdSimplex.δ (1 : Fin 3)),
      prismMap2_d1_d1, Category.assoc, hU₁, ← hdiag_s]
  have h_ls'0 : stdSimplex.δ (0 : Fin 3) ≫ lower_s' = SSet.yonedaEquiv.symm u.edge := by
    dsimp only [lower_s', σ₂]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 4)), ← Category.assoc (stdSimplex.δ (0 : Fin 3)),
      prismMap2_d0_d1, Category.assoc, hU_bot,
      ← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  have hld' := hpt2 h_ls'0
  have hlower2 : homMk γ_d ≫ homMk (sliceEdgeOfTriangle lower_K hlKd h_lK1 h_lK0) =
      homMk (sliceEdgeOfTriangle lower_s' hld' h_ls'1 h_ls'0) :=
    homMk_sliceEdgeOfTriangle_comp σ₂ (hσd hσ₂_0 hlKd) tγ lower_K lower_s' htγ_eq hσ₂_0 rfl
      htγd hlKd hld' htγ₁ htγ₀ h_lK1 h_lK0 h_ls'1 h_ls'0
  let id_t : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge
  have hσ₃_2 : stdSimplex.δ (2 : Fin 4) ≫ σ₃ = lower_s := by
    dsimp only [σ₃, lower_s]
    rw [← hU₁, ← Category.assoc, ← Category.assoc, prismMap3_d2]
  have hσ₃_1 : stdSimplex.δ (1 : Fin 4) ≫ σ₃ = lower_s' := by
    dsimp only [σ₃, lower_s', σ₂]
    rw [← Category.assoc, ← Category.assoc, prismMap3_d1]
  have hσ₃_0 : stdSimplex.δ (0 : Fin 4) ≫ σ₃ = id_t := by
    dsimp only [σ₃, id_t]
    rw [← hU_bot, ← Category.assoc, prismMap3_d0]
  have hid1 : stdSimplex.δ (1 : Fin 3) ≫ id_t = SSet.yonedaEquiv.symm u.edge := by
    dsimp only [id_t]; rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  have hid0 : stdSimplex.δ (0 : Fin 3) ≫ id_t = SSet.yonedaEquiv.symm u.edge := by
    dsimp only [id_t]; rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  have hidd := hpt2 hid0
  have hid_eq : sliceEdgeOfTriangle id_t hidd hid1 hid0 = Edge.id (overcategoryVertex u) :=
    sliceEdgeOfTriangle_id u hidd hid1 hid0
  have hlower3 := homMk_sliceEdgeOfTriangle_comp σ₃ (hσd hσ₃_0 hidd) lower_s id_t lower_s'
    hσ₃_2 hσ₃_0 hσ₃_1 hld hidd hld' h_ls1 h_ls0 hid1 hid0 h_ls'1 h_ls'0
  rw [hid_eq, HomotopyCategory.homMk_id, Category.comp_id] at hlower3
  exact ⟨hld, hud, hlKd, huKd, h_ls1, h_ls0, h_us1, h_us0, h_lK1, h_lK0, h_uK1, h_uK0,
    γ_d, hγ_proj, hlower2.trans hlower3.symm, hupper⟩

private theorem pairConeIsoSquare_leg_triangle (i : (Δ[0] : SSet.{u}) ⟶ twoPoints)
    (f : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
    (hf₀ : stdSimplex.δ (2 : Fin 3) ≫ f = upperLeg i ≫ pairConeIsoSquare.hom)
    (hf₁ : stdSimplex.δ (0 : Fin 3) ≫ f = lowerLeg i ≫ pairConeIsoSquare.hom) :
    (simplicialJoinStdIso.{u} 1 0).hom ≫ f =
      (simplicialJoinBifunctor.map ((simplicialJoinStdIso.{u} 0 0).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (joinAssoc (Δ[0] : SSet.{u}) twoPoints (Δ[0] : SSet.{u})).hom) ≫
        pairConeIsoSquare.hom := by
  rw [← Iso.eq_inv_comp]
  have eval_eq {h₁ h₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1]}
      (h2' : stdSimplex.δ (2 : Fin 3) ≫ h₁ = stdSimplex.δ (2 : Fin 3) ≫ h₂)
      (h0' : stdSimplex.δ (0 : Fin 3) ≫ h₁ = stdSimplex.δ (0 : Fin 3) ≫ h₂) : h₁ = h₂ := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    have e2 := congrArg (fun k ↦ SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv k)) h2'
    have e0 := congrArg (fun k ↦ SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv k)) h0'
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e2 e0
    fin_cases j
    · exact congrArg (· (0 : Fin 2)) e2
    · exact congrArg (· (1 : Fin 2)) e2
    · exact congrArg (· (1 : Fin 2)) e0
  have tri_ext {g₁ g₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h2 : stdSimplex.δ (2 : Fin 3) ≫ g₁ = stdSimplex.δ (2 : Fin 3) ≫ g₂)
      (h0 : stdSimplex.δ (0 : Fin 3) ≫ g₁ = stdSimplex.δ (0 : Fin 3) ≫ g₂) : g₁ = g₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact eval_eq (by rw [← Category.assoc, ← Category.assoc, h2])
        (by rw [← Category.assoc, ← Category.assoc, h0])
    · exact eval_eq (by rw [← Category.assoc, ← Category.assoc, h2])
        (by rw [← Category.assoc, ← Category.assoc, h0])
  apply tri_ext
  · rw [hf₀]
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base 1).symm
    have hja : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) twoPoints) (Δ[0] : SSet.{u}) ≫
        (joinAssoc (Δ[0] : SSet.{u}) twoPoints (Δ[0] : SSet.{u})).hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl twoPoints (Δ[0] : SSet.{u})) :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator _ _ _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hδ2]
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})),
      simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u})),
      simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) twoPoints) (Δ[0] : SSet.{u})), hja]
    dsimp only [upperLeg]
    simp only [Category.assoc]
  · rw [hf₁]
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hStd
      have hten : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
      rw [hten] at hStd
      have hStd' : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso.{u} 1 0).hom =
          (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := hStd
      rw [hStd', Iso.inv_hom_id_assoc]
    have h00 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) :=
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv
    have hinr_nat : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) =
        i ≫ simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) i
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hδ0]
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u}))),
      ← Functor.map_comp, prod_comp, Category.id_comp, h00,
      ← Category.assoc (simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))),
      ← Functor.map_comp, prod_comp, Category.id_comp, hinr_nat,
      ← Category.assoc (simplicialJoinBifunctor.map ((i ≫ simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints) ×ₘ 𝟙 (Δ[0] : SSet.{u})))]
    have hassoc : simplicialJoinBifunctor.map ((i ≫ simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinAssoc (Δ[0] : SSet.{u}) twoPoints (Δ[0] : SSet.{u})).hom =
        simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin twoPoints (Δ[0] : SSet.{u})) := by
      have h1 := LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator
        (Δ[0] : SSet.{u}) twoPoints (Δ[0] : SSet.{u})
      have h2 : (i ≫ simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints) ×ₘ 𝟙 (Δ[0] : SSet.{u}) =
          (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [prod_comp, Category.id_comp]
      rw [h2, Functor.map_comp, Category.assoc]
      exact congrArg (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) h1
    rw [hassoc]
    dsimp only [lowerLeg]
    simp only [Category.assoc]

/-- Two morphisms `φ, ψ : A ⟶ overcategoryVertex diag_K` in `C_{/d}` into the diagonal of a
pullback square `K` are equal in `Ho(C_{/d})` if their composites with the lower and upper triangle
projections of `K` agree. -/
private theorem eq_of_comp_pullback_projections [C.Quasicategory]
    {K : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hK : IsPullbackSquare K)
    {P c b d : C _⦋0⦌} {kl : Edge P c} {kt : Edge P b} {u : Edge c d} {r : Edge b d}
    (hKsq : IsSquareWithSides K kl kt u r)
    {diag_K : Edge P d} (hdiag_K : SSet.yonedaEquiv.symm diag_K.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ K)
    (hlKd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ K) =
      SSet.const d)
    (huKd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ K) =
      SSet.const d)
    (h_lK1 : stdSimplex.δ (1 : Fin 3) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ K) =
      SSet.yonedaEquiv.symm diag_K.edge)
    (h_lK0 : stdSimplex.δ (0 : Fin 3) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ K) =
      SSet.yonedaEquiv.symm u.edge)
    (h_uK1 : stdSimplex.δ (1 : Fin 3) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ K) =
      SSet.yonedaEquiv.symm diag_K.edge)
    (h_uK0 : stdSimplex.δ (0 : Fin 3) ≫
      (lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ K) =
      SSet.yonedaEquiv.symm r.edge)
    {A : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ ψ : HomotopyCategory.mk A ⟶ HomotopyCategory.mk (overcategoryVertex diag_K))
    (h₁ : φ ≫ homMk (sliceEdgeOfTriangle _ hlKd h_lK1 h_lK0) =
      ψ ≫ homMk (sliceEdgeOfTriangle _ hlKd h_lK1 h_lK0))
    (h₂ : φ ≫ homMk (sliceEdgeOfTriangle _ huKd h_uK1 h_uK0) =
      ψ ≫ homMk (sliceEdgeOfTriangle _ huKd h_uK1 h_uK0)) :
    φ = ψ := by
  let D := simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let Pt : SSet.{u} := Δ[0]
  let cK : simplicialJoin Pt (simplicialJoin twoPoints Pt) ⟶ C := pairConeIsoSquare.hom ≫ K
  have hd_y : simplicialJoinInr twoPoints Pt ≫ simplicialJoinInr Pt _ ≫ cK = SSet.const d := by
    have h₀ := congrArg (stdSimplex.δ 0 ≫ ·) hKsq.bottom
    rw [Edge.δ_zero_yonedaEquiv_symm, ← Category.assoc] at h₀
    dsimp only [cK, Pt]
    rw [← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) _), ← Category.assoc,
      corner_pairConeIsoSquare, ← SSet.yonedaEquiv_symm_zero d, h₀]
    congr 1; apply square_vertex_ext; rfl
  have hinr : simplicialJoinInr (simplicialJoin Pt twoPoints) Pt ≫ (joinAssoc Pt twoPoints Pt).hom =
      simplicialJoinInr twoPoints Pt ≫ simplicialJoinInr Pt _ := by
    rw [← Iso.eq_comp_inv, Category.assoc, inr_joinAssoc_inv, simplicialJoinInr_naturality,
      Category.id_comp]
  let q : simplicialJoin Pt twoPoints ⟶ D :=
    (simplicialOvercategoryHomEquiv _ _).symm ⟨(joinAssoc Pt twoPoints Pt).hom ≫ cK, by
      rw [← Category.assoc, hinr, Category.assoc, hd_y]⟩
  have hval : overcategoryJoinDiagram (SSet.const d) q = (joinAssoc Pt twoPoints Pt).hom ≫ cK :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hqc : overcategoryAmbientCone (SSet.const d) q = pairConeIsoSquare.hom ≫ K := by
    rw [overcategoryAmbientCone, hval, Iso.inv_hom_id_assoc]
  have hqlim : IsLimitDiagram q := by
    rw [isLimitDiagram_overcategory_iff, hqc]
    exact (isPullbackSquare_iff_pairCone K).1 hK
  have hpt {i : (Δ[0] : SSet.{u}) ⟶ twoPoints} {x : C _⦋0⦌} {e : Edge x d}
      (he : lowerLeg i ≫ pairConeIsoSquare.hom ≫ K = SSet.yonedaEquiv.symm e.edge) :
      i ≫ simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex e) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
    have hv : overcategoryJoinDiagram (SSet.const d) (SSet.const (overcategoryVertex e)) =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex e)]
      exact (simplicialOvercategoryVertexEquiv_apply_val _ _).symm.trans
        (simplicialOvercategoryVertexEquiv_overcategoryVertex e)
    rw [overcategoryJoinDiagram_comp, ← simplicialJoinInr_overcategoryAmbientCone, hqc, hv, ← he,
      lowerLeg]
    simp only [Category.assoc]
    exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso.{u} 0 0) _).symm
  have hq : simplicialJoinInr _ _ ≫ q =
      coprod.desc (SSet.const (overcategoryVertex u)) (SSet.const (overcategoryVertex r)) := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc]; exact hpt (by rw [← Category.assoc, lowerLeg_inl, hKsq.bottom])
    · rw [coprod.inr_desc]; exact hpt (by rw [← Category.assoc, lowerLeg_inr, hKsq.right])
  have hapex : SSet.yonedaEquiv (simplicialJoinInl Pt twoPoints ≫ q) = overcategoryVertex diag_K := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
    change overcategoryJoinDiagram (SSet.const d) (simplicialJoinInl Pt twoPoints ≫ q) = _
    rw [overcategoryJoinDiagram_comp, hval, ← Category.assoc]
    have h1 : simplicialJoinBifunctor.map (simplicialJoinInl Pt twoPoints ×ₘ 𝟙 Pt) ≫
        (joinAssoc Pt twoPoints Pt).hom =
        simplicialJoinBifunctor.map (𝟙 Pt ×ₘ simplicialJoinInr twoPoints Pt) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator Pt twoPoints Pt
    rw [h1, hdiag_K]
    change (simplicialJoinBifunctor.map (𝟙 Pt ×ₘ simplicialJoinInr twoPoints Pt) ≫
        pairConeIsoSquare.hom) ≫ K = ((simplicialJoinStdIso.{u} 0 0).hom ≫ lift (𝟙 _) (𝟙 _)) ≫ K
    congr 1
    rw [← Iso.inv_comp_eq]
    apply square_edge_ext
    · rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, inl_pairConeIsoSquare]
      apply square_vertex_ext; rfl
    · rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
        ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, corner_pairConeIsoSquare]
      apply square_vertex_ext; rfl
  have hleg_eq (i : (Δ[0] : SSet.{u}) ⟶ twoPoints)
      (f : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (hf₀ : stdSimplex.δ (2 : Fin 3) ≫ f = upperLeg i ≫ pairConeIsoSquare.hom)
      (hf₁ : stdSimplex.δ (0 : Fin 3) ≫ f = lowerLeg i ≫ pairConeIsoSquare.hom)
      (htd : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        (f ≫ K) = SSet.const d)
      {x : C _⦋0⦌} {e : Edge x d}
      (he1 : stdSimplex.δ (1 : Fin 3) ≫ (f ≫ K) = SSet.yonedaEquiv.symm diag_K.edge)
      (he0 : stdSimplex.δ (0 : Fin 3) ≫ (f ≫ K) = SSet.yonedaEquiv.symm e.edge) :
      SSet.yonedaEquiv.symm (sliceEdgeOfTriangle (f ≫ K) htd he1 he0).edge =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ i) ≫ q := by
    apply (simplicialOvercategoryHomEquiv _ Δ[1]).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv _ Δ[1] (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    change (simplicialJoinStdIso.{u} 1 0).hom ≫ f ≫ K =
      overcategoryJoinDiagram (SSet.const d)
        ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ i) ≫ q)
    rw [overcategoryJoinDiagram_comp, overcategoryJoinDiagram_comp, hval, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    change (simplicialJoinStdIso.{u} 1 0).hom ≫ f ≫ K =
      ((simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 Pt) ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 Pt ×ₘ i) ×ₘ 𝟙 Pt) ≫
          (joinAssoc Pt twoPoints Pt).hom) ≫ pairConeIsoSquare.hom) ≫ K
    rw [← Category.assoc ((simplicialJoinStdIso.{u} 1 0).hom) f K]
    exact congrArg (· ≫ K) (pairConeIsoSquare_leg_triangle i f hf₀ hf₁)
  have hev₁ : SSet.yonedaEquiv.symm (sliceEdgeOfTriangle _ hlKd h_lK1 h_lK0).edge =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl) ≫ q :=
    hleg_eq coprod.inl _
      (by rw [upperLeg_inl]; apply square_edge_ext <;> (apply square_vertex_ext; rfl))
      (by rw [lowerLeg_inl]; apply square_edge_ext <;> (apply square_vertex_ext; rfl))
      hlKd h_lK1 h_lK0
  have hev₂ : SSet.yonedaEquiv.symm (sliceEdgeOfTriangle _ huKd h_uK1 h_uK0).edge =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inr) ≫ q :=
    hleg_eq coprod.inr _
      (by rw [upperLeg_inr]; apply square_edge_ext <;> (apply square_vertex_ext; rfl))
      (by rw [lowerLeg_inr]; apply square_edge_ext <;> (apply square_vertex_ext; rfl))
      huKd h_uK1 h_uK0
  have key : ∀ (Z : D _⦋0⦌) (hZ : SSet.yonedaEquiv (simplicialJoinInl Pt twoPoints ≫ q) = Z)
      (φ' ψ' : HomotopyCategory.mk A ⟶ HomotopyCategory.mk Z)
      (e₁ : Edge Z (overcategoryVertex u)) (e₂ : Edge Z (overcategoryVertex r))
      (he₁' : SSet.yonedaEquiv.symm e₁.edge =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl) ≫ q)
      (he₂' : SSet.yonedaEquiv.symm e₂.edge =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inr) ≫ q)
      (h1' : φ' ≫ homMk e₁ = ψ' ≫ homMk e₁)
      (h2' : φ' ≫ homMk e₂ = ψ' ≫ homMk e₂),
      φ' = ψ' := by
    rintro _ rfl φ' ψ' e₁ e₂ he₁' he₂' h1' h2'
    obtain ⟨f, hf⟩ : ∃ f : Edge A (overcategoryVertex u), homMk f = φ' ≫ homMk e₁ :=
      exists_edge_of_homotopyCategory_hom (φ' ≫ homMk e₁)
    obtain ⟨k, hk⟩ := exists_sliceSourceHom_eq (f := f) (g := e₁) φ' hf.symm
    obtain ⟨k', hk'⟩ := exists_sliceSourceHom_eq (f := f) (g := e₁) ψ' (h1'.symm.trans hf.symm)
    have hkk' : k = k' :=
      hqlim.eq_of_sliceSourceHom_comp_eq hq he₁' he₂' (by rw [hk, hk']; exact h2')
    rw [← hk, ← hk', hkk']
  exact key (overcategoryVertex diag_K) hapex φ ψ (sliceEdgeOfTriangle _ hlKd h_lK1 h_lK0)
    (sliceEdgeOfTriangle _ huKd h_uK1 h_uK0) hev₁ hev₂ h₁ h₂

/-- **Symmetry and uniqueness of the gap map.** Let `s : Δ¹ ⊗ Δ¹ ⟶ C` be a square with sides
`l : a ⟶ c`, `t : a ⟶ b`, `u : c ⟶ d`, `r : b ⟶ d`. Suppose `F : v₀ ⟶ v₁` is the edge of
`Fun(Δ¹, C)` with `uncurry F = (β_ Δ[1] Δ[1]).hom ≫ s` (the transposed square) and `IsGapConnective n F`.
Let `P` be a `SlicePullback` along `u : c ⟶ d`, and let `γ : overcategoryVertex l ⟶ P.functor (overcategoryVertex r)`
be the morphism of `C_{/c}` factoring `s.overEdge` through `P.overEdge (overcategoryVertex r)` in
`Ho(ArrowsOver u)`. Then `γ` (projected to `C`) is `n`-connective. -/
theorem isNConnective_of_isGapConnective_transpose [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {n : WithBot (WithTop ℕ)}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {a b c d : C _⦋0⦌} {l : Edge a c} {t : Edge a b} {u : Edge c d} {r : Edge b d}
    (hs : IsSquareWithSides s l t u r)
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {F : Edge v₀ v₁}
    (hF : SSet.yonedaEquiv.symm F.edge = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ s))
    (hFconn : IsGapConnective n F)
    (P : SlicePullback (SSet.const c) (SSet.const d) (SSet.yonedaEquiv.symm u.edge))
    {γ : Edge (overcategoryVertex l) (P.functor.app (op ⦋0⦌) (overcategoryVertex r))}
    (hγ : homotopyCategoryMap (ArrowsOver.ofSource u) (homMk γ) ≫
        homMk (P.overEdge (overcategoryVertex r)) = homMk hs.overEdge) :
    IsNConnective n (γ.map (simplicialOvercategoryProjection _)) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨cs'⟩ := compStruct_of_homMk_comp_eq (e := γ.map (ArrowsOver.ofSource u))
    (f := P.overEdge (overcategoryVertex r)) (g := hs.overEdge) hγ
  let τ' : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm cs'.simplex ≫ ArrowsOver.toArrow u
  have hτ'₀ : stdSimplex.δ (0 : Fin 3) ≫ τ' = curry (P.objectSquare (overcategoryVertex r)) := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, cs'.d₀,
      SlicePullback.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap,
      pullback.lift_fst, SlicePullback.objectSquare, curry_uncurry]
  have hτ'₁ : stdSimplex.δ (1 : Fin 3) ≫ τ' = curry s := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, cs'.d₁,
      IsSquareWithSides.yonedaEquiv_symm_overEdge, pullback.lift_fst]
  have hτ'p : τ' ≫ arrowEndpoint C 1 = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    have hδ0 : (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm cs'.simplex ≫ ArrowsOver.toInterval u)) =
        (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1])) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_zero_comp_σ_zero, stdSimplex.δ_comp_yonedaEquiv_symm, cs'.d₀,
        SlicePullback.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap,
        pullback.lift_snd, IntervalCorrespondence.intervalEdge, lift_snd]
    have hδ1 : (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm cs'.simplex ≫ ArrowsOver.toInterval u)) =
        (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1])) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        stdSimplex_δ_one_comp_σ_zero, stdSimplex.δ_comp_yonedaEquiv_symm, cs'.d₁,
        IsSquareWithSides.yonedaEquiv_symm_overEdge, pullback.lift_snd]
    fin_cases i
    · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) hδ1
    · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) hδ0
    · exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 1) hδ0
  have hτ'₂0 : stdSimplex.δ (2 : Fin 3) ≫ τ' ≫ arrowEndpoint C 0 =
      SSet.yonedaEquiv.symm (γ.map (simplicialOvercategoryProjection _)).edge := by
    rw [← Category.assoc, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, cs'.d₂]
    change (SSet.yonedaEquiv.symm ((ArrowsOver.ofSource u).app (op ⦋1⦌) γ.edge) ≫
      ArrowsOver.toArrow u) ≫ arrowEndpoint C 0 = _
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
      ← Category.assoc (ArrowsOver.ofSource u), ArrowsOver.ofSource_toArrow,
      overcategoryArrow_source, SSet.yonedaEquiv_symm_comp]
    rfl
  let K_P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ P.objectSquare (overcategoryVertex r)
  have hPsq : IsSquareWithSides (P.objectSquare (overcategoryVertex r))
      (overVertexEdgeStruct c (P.functor.app (op ⦋0⦌) (overcategoryVertex r)))
      (Edge.mk (P.edge (overcategoryVertex r)).edge (P.edge (overcategoryVertex r)).src_eq
        ((P.edge (overcategoryVertex r)).tgt_eq.trans
          (simplicialOvercategoryProjection_overcategoryVertex r))) u r :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _, (P.objectSquare_zero _).symm,
      (P.objectSquare_one _).symm, by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct, overVertexEdgeStruct_overcategoryVertex]⟩
  have hPpb : IsPullbackSquare (P.objectSquare (overcategoryVertex r)) :=
    P.isPullbackSquare_objectSquare _
  have hKPcart : IsCartesianEdge (arrowEndpoint C 1) (curry K_P) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact (isPullbackSquare_swap _).2 hPpb
  have hKP_tgt : stdSimplex.δ (0 : Fin 2) ≫ curry K_P =
      stdSimplex.δ (0 : Fin 2) ≫ curry ((β_ _ _).hom ≫ s) := by
    apply SSet.yonedaEquiv.injective
    apply arrowVertex_ext
    have heq {sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} :
        (arrowVertexEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry sq))).edge =
          SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq) := by
      rw [arrowVertexEdge_edge_of_eq (curry sq) (stdSimplex.obj₀Equiv.symm 1), uncurry_curry]
      rw [← stdSimplex.δ_zero_eq_const, Equiv.symm_apply_apply]
    rw [heq, heq, ← hPsq.swapSelfProduct.right, ← hs.swapSelfProduct.right]
  have hKP_bot : curry K_P ≫ arrowEndpoint C 1 = curry ((β_ _ _).hom ≫ s) ≫ arrowEndpoint C 1 := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ K_P =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (β_ _ _).hom ≫ s
    rw [← hPsq.swapSelfProduct.bottom, ← hs.swapSelfProduct.bottom]
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hKPcart
    (e := curry ((β_ _ _).hom ≫ s)) hKP_tgt hKP_bot
  have hτp' : τ ≫ arrowEndpoint C 1 = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm r.edge := by
    rw [hτp, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    congr 1
    exact hs.swapSelfProduct.bottom.symm
  let KP_edge : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ curry K_P)) v₁ :=
    Edge.mk (SSet.yonedaEquiv (curry K_P))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hKP_tgt, ← hF, F.δ_zero_yonedaEquiv_symm,
        Equiv.apply_symm_apply])
  let Γ_P : Edge v₀ (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ curry K_P)) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hτ₁, ← hF, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hτ₀])
  have hΓP_conn : IsNConnective n (Γ_P.map (arrowEndpoint C 0)) :=
    isNConnective_of_isGapConnective_strict_triangle hC hFconn
      (by rw [show SSet.yonedaEquiv.symm KP_edge.edge = curry K_P from Equiv.symm_apply_apply _ _]; exact hKPcart)
      τ (Equiv.symm_apply_apply _ _).symm (hτ₀.trans (Equiv.symm_apply_apply _ _).symm)
      (hτ₁.trans hF.symm) (by rw [hF, hτp])
  let diag_s : Edge a d := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ s))
    (by
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, ← hs.left,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, l.src_eq])
    (by
      have h : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, ← hs.right,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, r.tgt_eq])
  let Pobj := (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
    (P.functor.app (op ⦋0⦌) (overcategoryVertex r))
  let diag_K : Edge Pobj d := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫
      P.objectSquare (overcategoryVertex r)))
    (by
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, ← hPsq.left,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.src_eq])
    (by
      have h : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, ← hPsq.right,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, r.tgt_eq])
  have hdiag_s : SSet.yonedaEquiv.symm diag_s.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ s := Equiv.symm_apply_apply _ _
  have hdiag_K : SSet.yonedaEquiv.symm diag_K.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ P.objectSquare (overcategoryVertex r) :=
    Equiv.symm_apply_apply _ _
  have hdiag_s_swap : SSet.yonedaEquiv.symm diag_s.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ ((β_ _ _).hom ≫ s) := by
    rw [hdiag_s, ← Category.assoc]; congr 1
  have hdiag_K_swap : SSet.yonedaEquiv.symm diag_K.edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ K_P := by
    rw [hdiag_K, ← Category.assoc]; congr 1
  obtain ⟨hld, hud, hlKd, huKd, h_ls1, h_ls0, h_us1, h_us0, h_lK1, h_lK0, h_uK1, h_uK0,
      γ_d', hγ_d'_proj, hγ_d'_lower, hγ_d'_upper⟩ :=
    exists_sliceGapMap_of_cartesian_triangle hs hPsq τ' hτ'₀ hτ'₁ hτ'p hdiag_s hdiag_K
  obtain ⟨hld₂, hud₂, hlKd₂, huKd₂, h_ls1₂, h_ls0₂, h_us1₂, h_us0₂, h_lK1₂, h_lK0₂, h_uK1₂, h_uK0₂,
      γ_d, hγ_d_proj, hγ_d_lower, hγ_d_upper⟩ :=
    exists_sliceGapMap_of_cartesian_triangle hs.swapSelfProduct hPsq.swapSelfProduct τ hτ₀ hτ₁ hτp'
      hdiag_s_swap hdiag_K_swap
  have hswap_lu {sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} :
      lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫
          ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ sq) =
        lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫ sq ∧
      lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1)) ≫
          ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ sq) =
        lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0)) ≫ sq := by
    constructor <;> (rw [← Category.assoc]; congr 1)
  have hse_eq {t₁ t₂ : (Δ[2] : SSet.{u}) ⟶ C} (ht : t₁ = t₂)
      (h1d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t₁ = SSet.const d)
      (h2d : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ t₂ = SSet.const d)
      {x y : C _⦋0⦌} {fx : Edge x d} {gy : Edge y d}
      (h11 : stdSimplex.δ (1 : Fin 3) ≫ t₁ = SSet.yonedaEquiv.symm fx.edge)
      (h10 : stdSimplex.δ (0 : Fin 3) ≫ t₁ = SSet.yonedaEquiv.symm gy.edge)
      (h21 : stdSimplex.δ (1 : Fin 3) ≫ t₂ = SSet.yonedaEquiv.symm fx.edge)
      (h20 : stdSimplex.δ (0 : Fin 3) ≫ t₂ = SSet.yonedaEquiv.symm gy.edge) :
      sliceEdgeOfTriangle t₁ h1d h11 h10 = sliceEdgeOfTriangle t₂ h2d h21 h20 := by
    subst ht; rfl
  rw [hse_eq hswap_lu.1 hlKd₂ huKd h_lK1₂ h_lK0₂ h_uK1 h_uK0,
      hse_eq hswap_lu.1 hld₂ hud h_ls1₂ h_ls0₂ h_us1 h_us0] at hγ_d_lower
  rw [hse_eq hswap_lu.2 huKd₂ hlKd h_uK1₂ h_uK0₂ h_lK1 h_lK0,
      hse_eq hswap_lu.2 hud₂ hld h_us1₂ h_us0₂ h_ls1 h_ls0] at hγ_d_upper
  have heq_d : homMk γ_d' = homMk γ_d :=
    eq_of_comp_pullback_projections hPpb hPsq hdiag_K hlKd huKd h_lK1 h_lK0 h_uK1 h_uK0
      (homMk γ_d') (homMk γ_d) (hγ_d'_lower.trans hγ_d_upper.symm)
      (hγ_d'_upper.trans hγ_d_lower.symm)
  have heq_C : homMk (γ_d'.map (simplicialOvercategoryProjection _)) =
      homMk (γ_d.map (simplicialOvercategoryProjection _)) :=
    congrArg (mapHomotopyCategory (simplicialOvercategoryProjection _)).map heq_d
  have hγ_d'_eq : (γ_d'.map (simplicialOvercategoryProjection _)).edge =
      (γ.map (simplicialOvercategoryProjection _)).edge :=
    SSet.yonedaEquiv.symm.injective (hγ_d'_proj.trans hτ'₂0)
  have hγ_d_eq : (γ_d.map (simplicialOvercategoryProjection _)).edge =
      (Γ_P.map (arrowEndpoint C 0)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hγ_d_proj]
    change stdSimplex.δ (2 : Fin 3) ≫ τ ≫ arrowEndpoint C 0 =
      SSet.yonedaEquiv.symm ((arrowEndpoint C 0).app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)))
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Category.assoc]
  have hγ_d_conn : IsNConnective n (γ_d.map (simplicialOvercategoryProjection _)) :=
    (isNConnective_iff_of_edge_eq hγ_d_eq n).2 hΓP_conn
  exact (isNConnective_iff_of_edge_eq hγ_d'_eq n).1
    ((isNConnective_iff_of_homMk_eq heq_C n).2 hγ_d_conn)

end GapSymmetry

/-! ### Induction on the sphere dimension `k` and Leibniz-cotensor connectivity -/

section LeibnizCotensorSpheres

variable {C : SSet.{u}}

/-- Finite limits exist in `Fun(Δ¹, C)` whenever they exist in `C`. -/
private theorem ConnectivityAmbient.exists_isLimitDiagram_arrow (hC : ConnectivityAmbient C)
    (K : SSet.{u}) [K.Finite] (d : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  let := hC.quasicategory
  obtain ⟨c₀, hc₀, hlim₀⟩ := hC.exists_isLimitDiagram K (d ≫ arrowEndpoint C 0)
  obtain ⟨c₁, hc₁, hlim₁⟩ := hC.exists_isLimitDiagram K (d ≫ arrowEndpoint C 1)
  obtain ⟨q, hq, h₀, h₁⟩ := exists_arrowCone_of_endpointCones d c₀ c₁ hc₀ hc₁ hlim₁
  exact ⟨q, hq, Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval q (h₀ ▸ hlim₀) (h₁ ▸ hlim₁)⟩

/-- If `o` is final in `C`, then `id_o` is final in `Fun(Δ¹, C)`. -/
private theorem isFinal_arrowVertexOfEdge_id [C.Quasicategory] {o : C _⦋0⦌} (ho : IsFinal C o) :
    IsFinal ((ihom (Δ[1] : SSet.{u})).obj C) (arrowVertexOfEdge (Edge.id o)) := by
  refine SliceClassification.isFinal_functor_of_pointwise fun t ↦ ?_
  have ht : t = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv t) := (Equiv.symm_apply_apply _ _).symm
  rw [ht]
  generalize stdSimplex.obj₀Equiv t = i
  fin_cases i
  · change IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertexOfEdge (Edge.id o)))
    rwa [arrowEndpoint_zero_app_arrowVertexOfEdge]
  · change IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertexOfEdge (Edge.id o)))
    rwa [arrowEndpoint_one_app_arrowVertexOfEdge]

/-- Gap connectivity of a limit-cone leg on a constant diagram does not depend on the choice of
limit cone. -/
private theorem isGapConnective_of_limitCone_eq [C.Quasicategory]
    {S : SSet.{u}} {n : WithBot (WithTop ℕ)}
    {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const v)
    (hlim₁ : IsLimitDiagram q₁) (hlim₂ : IsLimitDiagram q₂) (j : S _⦋0⦌)
    {e₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁)) v}
    {e₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂)) v}
    (he₁ : SSet.yonedaEquiv.symm e₁.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q₁)
    (he₂ : SSet.yonedaEquiv.symm e₂.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q₂)
    (h₁ : IsGapConnective n e₁) : IsGapConnective n e₂ := by
  let D := (ihom (Δ[1] : SSet.{u})).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ C
  let : (simplicialOvercategory (SSet.const v : S ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨T₁⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim₁ hq₁)
  obtain ⟨T₂⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim₂ hq₂)
  let iS : HomotopyCategory.mk (coneSliceVertex q₁ hq₁) ≅
      HomotopyCategory.mk (coneSliceVertex q₂ hq₂) := T₁.uniqueUpToIso T₂
  let r := constantSliceRestrict v (SSet.const j : (Δ[0] : SSet.{u}) ⟶ S)
  let iv := (mapHomotopyCategory r).mapIso iS
  have hv₁ : r.app (op ⦋0⦌) (coneSliceVertex q₁ hq₁) = overcategoryVertex e₁ :=
    (constantSliceRestrict_coneSliceVertex (SSet.const j) hq₁).trans
      (cotensorEvaluation_eq_overcategoryVertex hq₁ he₁)
  have hv₂ : r.app (op ⦋0⦌) (coneSliceVertex q₂ hq₂) = overcategoryVertex e₂ :=
    (constantSliceRestrict_coneSliceVertex (SSet.const j) hq₂).trans
      (cotensorEvaluation_eq_overcategoryVertex hq₂ he₂)
  let i : HomotopyCategory.mk (overcategoryVertex e₁) ≅
      HomotopyCategory.mk (overcategoryVertex e₂) :=
    eqToIso (congrArg HomotopyCategory.mk hv₁.symm) ≪≫ iv ≪≫
      eqToIso (congrArg HomotopyCategory.mk hv₂)
  let i₀ : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂)) :=
    { hom := sliceSourceHom i.hom
      inv := sliceSourceHom i.inv
      hom_inv_id := by rw [← sliceSourceHom_comp, i.hom_inv_id, sliceSourceHom_id]
      inv_hom_id := by rw [← sliceSourceHom_comp, i.inv_hom_id, sliceSourceHom_id] }
  exact isGapConnective_of_commSq i₀ (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id]; exact sliceSourceHom_comp_homMk i.hom) h₁

/-- Legs of a cone on a constant diagram at the endpoints of an edge of the shape are homotopic. -/
private theorem homMk_leg_eq_of_edge {D S : SSet.{u}} [D.Quasicategory] {v : D _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    {j j' : S _⦋0⦌} (γ : Edge j j')
    {ej ej' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) v}
    (hej : SSet.yonedaEquiv.symm ej.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q)
    (hej' : SSet.yonedaEquiv.symm ej'.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j') ≫ q) :
    homMk ej = homMk ej' := by
  let t : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso.{u} 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm γ.edge) ≫ q
  have hface (k : Fin 2) :
      stdSimplex.δ k.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ k) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have hStd := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ k)
    rw [CategoryTheory.Functor.map_id] at hStd
    have hten : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ k) =
        SimplexCategory.δ k.succ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      fin_cases k <;> fin_cases i <;> rfl
    rw [hten] at hStd
    have hStd' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ k) ≫
        (simplicialJoinStdIso.{u} 0 1).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ k.succ := hStd
    rw [hStd', Iso.inv_hom_id_assoc]
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm ej.edge := by
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) :=
      hface 1
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, h2, Category.assoc (simplicialJoinStdIso.{u} 0 0).inv,
      ← Functor.map_comp, prod_comp, Category.id_comp, γ.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, Category.assoc, hej]
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm ej'.edge := by
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) :=
      hface 0
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc (simplicialJoinStdIso.{u} 0 0).inv,
      ← Functor.map_comp, prod_comp, Category.id_comp, γ.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, Category.assoc, hej']
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (Edge.id v).edge := by
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply stdSimplex_map_ext; intro i; fin_cases i <;> rfl
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, hδ0, simplicialJoinInr_naturality, Category.assoc, hq,
      SSet.comp_const]
    have hconst_id : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ D) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm v := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst_id]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
    rfl
  have hcomp : homMk ej ≫ homMk (Edge.id v) = homMk ej' :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv t)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd2, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd0, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd1, Equiv.apply_symm_apply]))
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hcomp

/-- Base case `k = 0` of sphere Leibniz-cotensor connectivity: for an `m`-connective arrow `v`,
every leg of a limit cone on `∂Δ[1]` at `v` is `m`-gap-connective. -/
private theorem ConnectivityAmbient.isGapConnective_sphereZero (hC : ConnectivityAmbient C)
    (m : ℕ) {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hv : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge v))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hlim : IsLimitDiagram q)
    (j : (∂Δ[1] : SSet.{u}) _⦋0⦌)
    {e : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q)) v}
    (he : SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q) :
    IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) e := by
  let := hC.quasicategory
  let D := (ihom (Δ[1] : SSet.{u})).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ C
  have hD : IsCartesianFibration (arrowEndpoint D 1) :=
    SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hC.isCartesianFibration (Δ[1] : SSet.{u})
  obtain ⟨o, ho⟩ := hC.exists_isFinal
  let vo : D _⦋0⦌ := arrowVertexOfEdge (Edge.id o)
  have hvo : IsFinal D vo := isFinal_arrowVertexOfEdge_id ho
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal hvo
  obtain ⟨G, -⟩ : ∃ G : Edge v vo, homMk G = T.from (HomotopyCategory.mk v) :=
    exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk v))
  have hvo_conn : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (arrowVertexEdge vo) := by
    have hiso : IsIso (homMk (arrowVertexEdge vo)) := by
      have heq : (arrowVertexEdge vo).edge = (Edge.id o).edge :=
        arrowVertexEdge_arrowVertexOfEdge (Edge.id o)
      have h' : homMk (arrowVertexEdge vo) = eqToHom (congrArg HomotopyCategory.mk
          (arrowEndpoint_zero_app_arrowVertexOfEdge (Edge.id o))) ≫
          homMk (Edge.id o) ≫ eqToHom (congrArg HomotopyCategory.mk
          (arrowEndpoint_one_app_arrowVertexOfEdge (Edge.id o)).symm) := by
        have key : ∀ {a b : C _⦋0⦌} (f : Edge a b) (ha : a = o) (hb : b = o)
            (_ : f.edge = (Edge.id o).edge),
            homMk f = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk (Edge.id o) ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          rintro _ _ f rfl rfl hf; rw [Edge.ext hf, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact key (arrowVertexEdge vo) (arrowEndpoint_zero_app_arrowVertexOfEdge (Edge.id o))
          (arrowEndpoint_one_app_arrowVertexOfEdge (Edge.id o)) heq
      rw [h', HomotopyCategory.homMk_id]; infer_instance
    exact isNConnective_of_isIso _ hiso _
  have hG : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) G :=
    hC.isGapConnective_of_isNConnective_succ G hv hvo_conn
  obtain ⟨p', F₁, F₂, S_sq, hS_sq, hS_sq_sides⟩ :=
    exists_isPullbackSquare_isSquareWithSides hD G G
  have hF₁ : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) F₁ :=
    hC.isGapConnective_left_of_isPullbackSquare hS_sq hS_sq_sides hG
  -- Convert the pullback square `S_sq` over the final object `vo` into a `twoPoints` limit cone in `D`.
  let Pt : SSet.{u} := Δ[0]
  let cS : simplicialJoin Pt (simplicialJoin twoPoints Pt) ⟶ D := pairConeIsoSquare.hom ≫ S_sq
  have hvo_y : simplicialJoinInr twoPoints Pt ≫ simplicialJoinInr Pt _ ≫ cS = SSet.const vo := by
    have h₀ := congrArg (stdSimplex.δ 0 ≫ ·) hS_sq_sides.bottom
    rw [Edge.δ_zero_yonedaEquiv_symm, ← Category.assoc] at h₀
    dsimp only [cS, Pt]
    rw [← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) _), ← Category.assoc,
      corner_pairConeIsoSquare, ← SSet.yonedaEquiv_symm_zero vo, h₀]
    congr 1; apply square_vertex_ext; rfl
  have hinr : simplicialJoinInr (simplicialJoin Pt twoPoints) Pt ≫ (joinAssoc Pt twoPoints Pt).hom =
      simplicialJoinInr twoPoints Pt ≫ simplicialJoinInr Pt _ := by
    rw [← Iso.eq_comp_inv, Category.assoc, inr_joinAssoc_inv, simplicialJoinInr_naturality,
      Category.id_comp]
  let q' : simplicialJoin Pt twoPoints ⟶ simplicialOvercategory (SSet.const vo : Pt ⟶ D) :=
    (simplicialOvercategoryHomEquiv _ _).symm ⟨(joinAssoc Pt twoPoints Pt).hom ≫ cS, by
      rw [← Category.assoc, hinr, Category.assoc, hvo_y]⟩
  have hval : overcategoryJoinDiagram (SSet.const vo) q' = (joinAssoc Pt twoPoints Pt).hom ≫ cS :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hqc : overcategoryAmbientCone (SSet.const vo) q' = pairConeIsoSquare.hom ≫ S_sq := by
    rw [overcategoryAmbientCone, hval, Iso.inv_hom_id_assoc]
  have hq'lim : IsLimitDiagram q' := by
    rw [isLimitDiagram_overcategory_iff, hqc]
    exact (isPullbackSquare_iff_pairCone S_sq).1 hS_sq
  let π := simplicialOvercategoryProjection (SSet.const vo : Pt ⟶ D)
  have hq₂lim : IsLimitDiagram (q' ≫ π) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal hvo) _).2 hq'lim
  have hpt {i : Pt ⟶ twoPoints}
      (he' : lowerLeg i ≫ pairConeIsoSquare.hom ≫ S_sq = SSet.yonedaEquiv.symm G.edge) :
      i ≫ simplicialJoinInr Pt twoPoints ≫ q' = SSet.const (overcategoryVertex G) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
    have hvG : overcategoryJoinDiagram (SSet.const vo) (SSet.const (overcategoryVertex G)) =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm G.edge := by
      rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex G)]
      exact (simplicialOvercategoryVertexEquiv_apply_val _ _).symm.trans
        (simplicialOvercategoryVertexEquiv_overcategoryVertex G)
    rw [overcategoryJoinDiagram_comp, ← simplicialJoinInr_overcategoryAmbientCone, hqc, hvG, ← he',
      lowerLeg]
    simp only [Category.assoc]
    exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso.{u} 0 0) _).symm
  have hq'inr : simplicialJoinInr Pt twoPoints ≫ q' = SSet.const (overcategoryVertex G) := by
    apply coprod.hom_ext
    · rw [hpt (by rw [← Category.assoc, lowerLeg_inl, hS_sq_sides.bottom]), SSet.comp_const]
    · rw [hpt (by rw [← Category.assoc, lowerLeg_inr, hS_sq_sides.right]), SSet.comp_const]
  have hq₂inr : simplicialJoinInr Pt twoPoints ≫ (q' ≫ π) = SSet.const v := by
    rw [← Category.assoc, hq'inr, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]
  have hleg_inl : (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl) ≫ (q' ≫ π) =
      SSet.yonedaEquiv.symm F₁.edge := by
    rw [← Category.assoc (simplicialJoinBifunctor.map _), simplicialOvercategoryProjection_homEquiv]
    change (simplicialJoinStdIso.{u} 0 0).inv ≫ simplicialJoinInl _ Pt ≫
      overcategoryJoinDiagram (SSet.const vo) (simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl) ≫ q') = _
    have hja : simplicialJoinInl (simplicialJoin Pt twoPoints) Pt ≫
        (joinAssoc Pt twoPoints Pt).hom =
        simplicialJoinBifunctor.map (𝟙 Pt ×ₘ simplicialJoinInl twoPoints Pt) :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Pt twoPoints Pt
    rw [overcategoryJoinDiagram_comp, hval,
      ← Category.assoc (simplicialJoinInl (simplicialJoin Pt Pt) Pt),
      simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin Pt twoPoints) Pt), hja]
    change (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl) ≫
        simplicialJoinBifunctor.map (𝟙 Pt ×ₘ simplicialJoinInl twoPoints Pt) ≫
          pairConeIsoSquare.hom ≫ S_sq = _
    rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 Pt ×ₘ coprod.inl)),
      ← Category.assoc (simplicialJoinStdIso.{u} 0 0).inv]
    change (upperLeg (coprod.inl : Pt ⟶ twoPoints) ≫ pairConeIsoSquare.hom) ≫ S_sq = _
    rw [upperLeg_inl, hS_sq_sides.left]
  have hapex_eq : SSet.yonedaEquiv (simplicialJoinInl Pt twoPoints ≫ (q' ≫ π)) = p' := by
    have hδ := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hleg_inl
    rw [F₁.δ_one_yonedaEquiv_symm, ← Category.assoc, ← Category.assoc,
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality,
      Category.id_comp] at hδ
    have h' := congrArg SSet.yonedaEquiv hδ
    rwa [Equiv.apply_symm_apply] at h'
  -- Transport `F₁` to `q` at `j₀ := twoPointsBoundaryIso.hom (inl)`, then to arbitrary `j`.
  let k₀ : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inl
  have hk₀ : (SSet.const k₀ : Pt ⟶ twoPoints) = coprod.inl := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let j₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ := twoPointsBoundaryIso.hom.app (op ⦋0⦌) k₀
  obtain ⟨g, hg⟩ := exists_iso_boundary_one j₀ j
  let φ : twoPoints ⟶ (∂Δ[1] : SSet.{u}) := twoPointsBoundaryIso.hom ≫ g.hom
  have hφ_we : simplicialGeometricWeakEquivalences φ :=
    simplicialGeometricWeakEquivalences.of_isIso _
  let q_pre : simplicialJoin Pt twoPoints ⟶ D :=
    simplicialJoinBifunctor.map (𝟙 Pt ×ₘ φ) ≫ q
  have hq_pre_inr : simplicialJoinInr Pt twoPoints ≫ q_pre = SSet.const v := by
    dsimp only [q_pre]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const]
  have hq_pre_lim : IsLimitDiagram q_pre :=
    hlim.precomp_of_weakEquivalence hq φ hφ_we
  have hapex_pre : simplicialJoinInl Pt twoPoints ≫ q_pre =
      simplicialJoinInl Pt (∂Δ[1] : SSet.{u}) ≫ q := by
    dsimp only [q_pre]; rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  have hφk₀ : (SSet.const k₀ : Pt ⟶ twoPoints) ≫ φ = SSet.const j := by
    rw [SSet.const_comp]; dsimp only [φ]
    exact congrArg SSet.const (by
      change g.hom.app (op ⦋0⦌) (twoPointsBoundaryIso.hom.app (op ⦋0⦌) k₀) = j; exact hg)
  have he_pre : SSet.yonedaEquiv.symm (e.ofEq (congrArg SSet.yonedaEquiv hapex_pre.symm) rfl).edge =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 Pt ×ₘ SSet.const k₀) ≫ q_pre := by
    change SSet.yonedaEquiv.symm e.edge = _
    dsimp only [q_pre]
    rw [he, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
      Category.id_comp, hφk₀]
  have hF₁' : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (F₁.ofEq hapex_eq.symm rfl) :=
    isGapConnective_of_edge_eq (F := F₁) (G := F₁.ofEq hapex_eq.symm rfl) rfl hF₁
  have hres := isGapConnective_of_limitCone_eq hq₂inr hq_pre_inr hq₂lim hq_pre_lim k₀
    (by change SSet.yonedaEquiv.symm F₁.edge = _; rw [hk₀, hleg_inl]) he_pre hF₁'
  exact isGapConnective_of_edge_eq (F := e.ofEq (congrArg SSet.yonedaEquiv hapex_pre.symm) rfl)
    (G := e) rfl hres

/-- **Leibniz-cotensor connectivity for spheres in `Fun(Δ¹, C)`.** If `v : x ⟶ y` is an
`(m + k)`-connective morphism in `ConnectivityAmbient C` and `q : Δ⁰ ⋆ ∂Δ[k + 1] ⟶ Fun(Δ¹, C)`
is a limit cone on the constant diagram at `v`, then:
1. every evaluation leg `v ^ Sᵏ ⟶ v` is `m`-gap-connective;
2. the cotensor arrow `v ^ Sᵏ : x ^ Sᵏ ⟶ y ^ Sᵏ` is `m`-connective. -/
theorem ConnectivityAmbient.isGapConnective_and_isNConnective_sphereCotensor
    (hC : ConnectivityAmbient C) (k : ℕ) :
    ∀ (m : ℕ) {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌},
      IsNConnective (((m + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge v) →
      ∀ {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ⟶
          (ihom (Δ[1] : SSet.{u})).obj C},
        simplicialJoinInr _ _ ≫ q = SSet.const v → IsLimitDiagram q →
        (∀ (j : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌)
          {e : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q)) v},
          SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q →
          IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) e) ∧
        IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
          (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q))) := by
  let := hC.quasicategory
  let D := (ihom (Δ[1] : SSet.{u})).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ C
  induction k with
  | zero =>
    intro m v hv q hq hlim
    have hleg : ∀ (j : (∂Δ[1] : SSet.{u}) _⦋0⦌)
        {e : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q)) v},
        SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q →
        IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) e :=
      fun j _ he ↦ hC.isGapConnective_sphereZero m hv hq hlim j he
    refine ⟨hleg, ?_⟩
    let j : (∂Δ[1] : SSet.{u}) _⦋0⦌ := LeanFormalizations.Quasicategories.boundaryLastVertex 0
    obtain ⟨e, he⟩ := exists_edge_cotensorEvaluation q hq j
    exact hC.isNConnective_source_of_isGapConnective (hleg j he) hv
  | succ k ih =>
    intro m v hv q hq hlim
    have hv_m1k : IsNConnective ((((m + 1) + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (arrowVertexEdge v) := by
      rwa [show (m + 1) + k = m + (k + 1) by omega]
    have hv_m : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (arrowVertexEdge v) :=
      hv.mono (by exact_mod_cast Nat.le_add_right m (k + 1))
    -- Step 1: Take a limit cone `q_k` on `∂Δ[k + 1]` at `v`; by IH its apex `p_k` is `(m + 1)`-connective.
    obtain ⟨q_k, hq_k, hlim_k⟩ := hC.exists_isLimitDiagram_arrow (∂Δ[k + 1] : SSet.{u}) (SSet.const v)
    have hpk_conn : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q_k))) :=
      (ih (m + 1) hv_m1k hq_k hlim_k).2
    -- Step 2: The constant cone map `δ : v ⟶ p_k` is `m`-gap-connective.
    obtain ⟨κ_k, hk⟩ := hlim_k.exists_isConstantConeMorphism hq_k
    have hδ : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) hk.apexEdge :=
      hC.isGapConnective_of_isNConnective_succ hk.apexEdge hv_m hpk_conn
    -- Step 3: Restrict `q` along `twoPointsJoinToSphere k : twoPoints ⋆ ∂Δ[k + 1] ⟶ ∂Δ[k + 2]`.
    let q_pre : simplicialJoin (Δ[0] : SSet.{u})
        (simplicialJoin twoPoints (∂Δ[k + 1] : SSet.{u})) ⟶ D :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoPointsJoinToSphere.{u} k) ≫ q
    have hq_pre_inr : simplicialJoinInr _ _ ≫ q_pre = SSet.const v := by
      dsimp only [q_pre]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const]
    have hq_pre_lim : IsLimitDiagram q_pre :=
      hlim.precomp_of_weakEquivalence hq (twoPointsJoinToSphere.{u} k)
        (weakEquivalence_twoPointsJoinToSphere.{u} k)
    -- Step 4: Iterated cotensor in `D_{/p_k}` for `twoPoints ⋆ ∂Δ[k + 1]`.
    obtain ⟨q', κ', h', R, ρ, hρ, hlim', hlimR, -, hκ'_proj⟩ :=
      hk.exists_iterated_restrict hlim_k ⟨q_pre, hq_pre_inr, hq_pre_lim⟩
    let pk := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ≫ q_k)
    let π := simplicialOvercategoryProjection (SSet.const pk : (Δ[0] : SSet.{u}) ⟶ D)
    have hq'_proj : q' ≫ π =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinInl twoPoints (∂Δ[k + 1] : SSet.{u})) ≫ R := by
      rw [← h'.target, Category.assoc, hκ'_proj, ← Category.assoc, ← Functor.map_comp, prod_comp,
        Category.comp_id, Category.id_comp, ← hρ.target, ← Category.assoc, ← Functor.map_comp,
        prod_comp, Category.id_comp, Category.comp_id]
    -- Step 5: Self-product square in `D` for `q'` over `p_k`.
    let k₁ : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inl
    let k₂ : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inr
    have hk₁ : (SSet.const k₁ : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inl := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hk₂ : (SSet.const k₂ : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inr := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    obtain ⟨ev₁, hev₁⟩ := exists_edge_cotensorEvaluation q' h'.inr_comp_target k₁
    obtain ⟨ev₂, hev₂⟩ := exists_edge_cotensorEvaluation q' h'.inr_comp_target k₂
    rw [hk₁] at hev₁
    rw [hk₂] at hev₂
    obtain ⟨S_sq, hS_sq, hS_sq_sides⟩ :=
      hlim'.exists_isPullbackSquare_twoPoints h'.inr_comp_target hev₁ hev₂
    have hδ_ov : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (overVertexEdgeStruct pk (overcategoryVertex hk.apexEdge)) :=
      isGapConnective_of_edge_eq (overVertexEdgeStruct_overcategoryVertex hk.apexEdge).symm hδ
    have hev₁_gap : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (ev₁.map π) :=
      hC.isGapConnective_left_of_isPullbackSquare hS_sq hS_sq_sides hδ_ov
    -- Step 6: `ev₁.map π` is the leg of `R` at `j₀ := simplicialJoinInl k₁`.
    let j₀ : (simplicialJoin twoPoints (∂Δ[k + 1] : SSet.{u})) _⦋0⦌ :=
      (simplicialJoinInl twoPoints (∂Δ[k + 1] : SSet.{u})).app (op ⦋0⦌) k₁
    have hj₀ : (SSet.const j₀ : (Δ[0] : SSet.{u}) ⟶ simplicialJoin twoPoints (∂Δ[k + 1] : SSet.{u})) =
        coprod.inl ≫ simplicialJoinInl twoPoints (∂Δ[k + 1] : SSet.{u}) := by
      rw [← hk₁, SSet.const_comp]
    have hapex_R : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ R) =
        π.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q')) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hq'_proj, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp]
    have hev₁_R : SSet.yonedaEquiv.symm
        ((ev₁.map π).ofEq hapex_R.symm (simplicialOvercategoryProjection_overcategoryVertex _)).edge =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j₀) ≫ R := by
      change SSet.yonedaEquiv.symm (ev₁.map π).edge = _
      rw [show SSet.yonedaEquiv.symm (ev₁.map π).edge = SSet.yonedaEquiv.symm ev₁.edge ≫ π from
        (SSet.yonedaEquiv_symm_comp ev₁.edge π).symm, hev₁, Category.assoc, Category.assoc,
        hq'_proj, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
        Category.id_comp, hj₀]
    -- Step 7: Transport from `R` to `q_pre` (hence to `q` at `j₁ := twoPointsJoinToSphere k j₀`).
    let j₁ : (∂Δ[k + 2] : SSet.{u}) _⦋0⦌ := (twoPointsJoinToSphere.{u} k).app (op ⦋0⦌) j₀
    obtain ⟨e₁, he₁⟩ := exists_edge_cotensorEvaluation q hq j₁
    have hapex_pre : simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q_pre =
        simplicialJoinInl (Δ[0] : SSet.{u}) (∂Δ[k + 2] : SSet.{u}) ≫ q := by
      dsimp only [q_pre]; rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    have he₁_pre : SSet.yonedaEquiv.symm
        (e₁.ofEq (congrArg SSet.yonedaEquiv hapex_pre.symm) rfl).edge =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j₀) ≫ q_pre := by
      change SSet.yonedaEquiv.symm e₁.edge = _
      dsimp only [q_pre]
      rw [he₁, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
        Category.id_comp, SSet.const_comp]
    have he₁_gap : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) e₁ :=
      isGapConnective_of_edge_eq (F := e₁.ofEq (congrArg SSet.yonedaEquiv hapex_pre.symm) rfl)
        (G := e₁) rfl
        (isGapConnective_of_limitCone_eq hρ.inr_comp_target hq_pre_inr hlimR hq_pre_lim j₀
          hev₁_R he₁_pre
          (isGapConnective_of_edge_eq (F := ev₁.map π)
            (G := (ev₁.map π).ofEq hapex_R.symm (simplicialOvercategoryProjection_overcategoryVertex _))
            rfl hev₁_gap))
    -- Step 8: Connect `j₁` to any vertex `j` of `∂Δ[k + 2]` by an edge.
    have hleg : ∀ (j : (∂Δ[k + 2] : SSet.{u}) _⦋0⦌)
        {e : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q)) v},
        SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const j) ≫ q →
        IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) e := by
      intro j e he
      have hhom : homMk e = homMk e₁ := by
        obtain h | h := le_total (stdSimplex.obj₀Equiv j.1) (stdSimplex.obj₀Equiv j₁.1)
        · obtain ⟨γ⟩ := nonempty_edge_boundary j j₁ h
          exact homMk_leg_eq_of_edge hq γ he he₁
        · obtain ⟨γ⟩ := nonempty_edge_boundary j₁ j h
          exact (homMk_leg_eq_of_edge hq γ he₁ he).symm
      exact isGapConnective_of_commSq (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, hhom]) he₁_gap
    refine ⟨hleg, ?_⟩
    exact hC.isNConnective_source_of_isGapConnective he₁_gap hv_m

/-- **Leibniz-cotensor connectivity for spheres (gap map form).** Let `C` be an ∞-category with
the exactness properties of an ∞-topos (`ConnectivityAmbient C`), and let `p : x ⟶ y` be an
`(m + k)`-connective morphism of `C`. Let `c₀` and `c₁` be limit cones for the `k`-sphere cotensors
`x ^ Sᵏ` and `y ^ Sᵏ`, let `j` be a base point of `Sᵏ = ∂Δ[k + 1]`, and let `P` be a slice pullback
along `p`. If `γ : x ^ Sᵏ ⟶ p^* (y ^ Sᵏ)` is the Leibniz-cotensor gap map in `C_{/x}` factoring
`arrowConeSquareClass p hc₀ hc₁ hlim₁ j` through `P.overEdge`, then:
1. the underlying morphism `γ` in `C` is `m`-connective;
2. `γ` is `m`-connective as a morphism of `C_{/x}`. -/
theorem ConnectivityAmbient.isNConnective_leibnizCotensor_gapMap [C.Quasicategory]
    (hC : ConnectivityAmbient C) (k m : ℕ) {x y : C _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((m + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
    (j : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm p.edge))
    {γ : Edge (cotensorEvaluation c₀ hc₀ j)
      (P.functor.app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ j))}
    (hγ : homotopyCategoryMap (ArrowsOver.ofSource p) (homMk γ) ≫
        homMk (P.overEdge (cotensorEvaluation c₁ hc₁ j)) =
      arrowConeSquareClass p hc₀ hc₁ hlim₁ j) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (γ.map (simplicialOvercategoryProjection _)) ∧
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) γ := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  -- Step 1: Build the limit cone `q` in `Fun(Δ¹, C)` over `p` with evaluations `c₀` and `c₁`.
  obtain ⟨q, hq, h₀, h₁⟩ := exists_arrowCone p c₀ c₁ hc₀ hc₁ hlim₁
  have hlimq : IsLimitDiagram q :=
    Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval q (h₀ ▸ hlim₀) (h₁ ▸ hlim₁)
  -- Step 2: The evaluation leg `F : apex q ⟶ arrowVertexOfEdge p` at `j` is `m`-gap-connective.
  obtain ⟨F, hF⟩ := exists_edge_cotensorEvaluation q hq j
  have hpv : IsNConnective (((m + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (arrowVertexEdge (arrowVertexOfEdge p)) :=
    (isNConnective_iff_of_edge_eq (arrowVertexEdge_arrowVertexOfEdge p) _).2 hp
  have hFgap : IsGapConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) F :=
    (hC.isGapConnective_and_isNConnective_sphereCotensor k m hpv hq hlimq).1 j hF
  -- Step 3: Form the transposed square `s` whose `overEdge` is `arrowConeSquare p hq hc₀ hc₁ h₀ h₁ j`.
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry (SSet.yonedaEquiv.symm F.edge)
  have hFsq := isSquareWithSides_uncurry_edge F
  let l : Edge ((arrowEndpoint C 0).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) x :=
    (F.map (arrowEndpoint C 0)).ofEq rfl (arrowEndpoint_zero_app_arrowVertexOfEdge p)
  let r : Edge ((arrowEndpoint C 1).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) y :=
    (F.map (arrowEndpoint C 1)).ofEq rfl (arrowEndpoint_one_app_arrowVertexOfEdge p)
  have hs : IsSquareWithSides s l (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))
      p r :=
    hFsq.swapSelfProduct.of_edge_eq rfl rfl (arrowVertexEdge_arrowVertexOfEdge p).symm rfl
  -- Step 4: Identify `cotensorEvaluation c₀ hc₀ j` with `overcategoryVertex l` and similarly for `r`.
  have hcotq : cotensorEvaluation q hq j = overcategoryVertex F :=
    cotensorEvaluation_eq_overcategoryVertex hq hF
  have hcot₀ : cotensorEvaluation c₀ hc₀ j = overcategoryVertex l := by
    have h0' : (arrowSliceSource p).app (op ⦋0⦌) (cotensorEvaluation q hq j) =
        cotensorEvaluation c₀ hc₀ j := by
      subst h₀; exact sliceMapOfEq_cotensorEvaluation _ _ q hq hc₀ j
    rw [← h0', hcotq]
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [arrowSliceSource, sliceMapOfEq]
    rw [simplicialOvercategoryHomEquiv_change,
      ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    congr 1
    exact SSet.yonedaEquiv_symm_comp F.edge (arrowEndpoint C 0)
  have hcot₁ : cotensorEvaluation c₁ hc₁ j = overcategoryVertex r := by
    have h1' : (arrowSliceTarget p).app (op ⦋0⦌) (cotensorEvaluation q hq j) =
        cotensorEvaluation c₁ hc₁ j := by
      subst h₁; exact sliceMapOfEq_cotensorEvaluation _ _ q hq hc₁ j
    rw [← h1', hcotq]
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [arrowSliceTarget, sliceMapOfEq]
    rw [simplicialOvercategoryHomEquiv_change,
      ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    congr 1
    exact SSet.yonedaEquiv_symm_comp F.edge (arrowEndpoint C 1)
  -- Step 5: Identify `hs.overEdge` with `arrowConeSquare p hq hc₀ hc₁ h₀ h₁ j`.
  have hoverEdge_eq : (arrowConeSquare p hq hc₀ hc₁ h₀ h₁ j).edge = hs.overEdge.edge := by
    rw [arrowConeSquare_edge, hcotq]
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_arrowSliceSquare, IsSquareWithSides.yonedaEquiv_symm_overEdge]
    apply pullback.hom_ext
    · rw [Category.assoc, arrowSliceSquares, pullback.lift_fst, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, arrowSliceSquaresMap, ← Category.assoc]
      have hw : (overcategoryArrow (SSet.const (arrowVertexOfEdge p))).app (op ⦋0⦌)
          (overcategoryVertex F) = arrowVertexOfEdge F := by
        apply arrowVertex_ext
        rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex,
          arrowVertexEdge_arrowVertexOfEdge]
      have hconst : (SSet.const (overcategoryVertex F) : (Δ[1] : SSet.{u}) ⟶ ArrowSlice p) ≫
          overcategoryArrow (SSet.const (arrowVertexOfEdge p)) = SSet.const (arrowVertexOfEdge F) := by
        rw [SSet.const_comp, hw]
      have huc : ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
          (SSet.const (overcategoryVertex F) : (Δ[1] : SSet.{u}) ⟶ ArrowSlice p))) ≫
          uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge p)))) =
          ((Δ[1] : SSet.{u}) ◁ fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) ≫
            uncurry (SSet.yonedaEquiv.symm F.edge) := by
        rw [← uncurry_natural_left, ← uncurry_natural_left, hconst,
          uncurry_const_arrowVertexOfEdge, uncurry_natural_left]
      have hperm : ((Δ[1] : SSet.{u}) ◁ lift (SSet.const (overcategoryVertex F)) (𝟙 (Δ[1] : SSet.{u}))) ≫
          lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
          lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫
            ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
              (SSet.const (overcategoryVertex F) : (Δ[1] : SSet.{u}) ⟶ ArrowSlice p))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hperm, Category.assoc, huc, ← Category.assoc]
      exact congrArg (· ≫ uncurry (SSet.yonedaEquiv.symm F.edge))
        (by apply CartesianMonoidalCategory.hom_ext <;> simp)
    · rw [Category.assoc, arrowSliceSquares, pullback.lift_snd, lift_snd, pullback.lift_snd]
  -- Step 6: Apply `isNConnective_of_isGapConnective_transpose` to `γ`.
  let γ' : Edge (overcategoryVertex l) (P.functor.app (op ⦋0⦌) (overcategoryVertex r)) :=
    γ.ofEq hcot₀ (congrArg (P.functor.app (op ⦋0⦌)) hcot₁)
  have hγ' : homotopyCategoryMap (ArrowsOver.ofSource p) (homMk γ') ≫
      homMk (P.overEdge (overcategoryVertex r)) = homMk hs.overEdge := by
    rw [arrowConeSquareClass_eq p hc₀ hc₁ hlim₀ hlim₁ j hq h₀ h₁] at hγ
    have key : ∀ (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
        (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
        (hu : u = overcategoryVertex l) (hv : v = overcategoryVertex r)
        (g : Edge u (P.functor.app (op ⦋0⦌) v))
        (sqE : Edge ((ArrowsOver.ofSource p).app (op ⦋0⦌) u) ((ArrowsOver.ofTarget p).app (op ⦋0⦌) v))
        (hsqE : sqE.edge = hs.overEdge.edge)
        (hg : homotopyCategoryMap (ArrowsOver.ofSource p) (homMk g) ≫ homMk (P.overEdge v) =
          homMk sqE),
        homotopyCategoryMap (ArrowsOver.ofSource p)
            (homMk (g.ofEq hu (congrArg (P.functor.app (op ⦋0⦌)) hv))) ≫
          homMk (P.overEdge (overcategoryVertex r)) = homMk hs.overEdge := by
      rintro _ _ rfl rfl g sqE hsqE hg
      rwa [Edge.ext hsqE] at hg
    exact key _ _ hcot₀ hcot₁ γ (arrowConeSquare p hq hc₀ hc₁ h₀ h₁ j) hoverEdge_eq hγ
  have hF_curry : SSet.yonedaEquiv.symm F.edge = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ s) := by
    dsimp only [s]
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]
  have hproj' := isNConnective_of_isGapConnective_transpose hC.isCartesianFibration hs hF_curry
    hFgap P hγ'
  have hproj : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (γ.map (simplicialOvercategoryProjection _)) :=
    (isNConnective_iff_of_edge_eq (f := γ'.map (simplicialOvercategoryProjection _))
      (f' := γ.map (simplicialOvercategoryProjection _)) rfl _).1 hproj'
  exact ⟨hproj, (isNConnective_iff_map_sliceProjection _ hC.exists_isInfinityColimit γ _).2 hproj⟩

end LeibnizCotensorSpheres

end

end HigherToposTheory
