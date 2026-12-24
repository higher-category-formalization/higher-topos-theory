module

public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter7.EilenbergMacLaneDelooping
public import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.IteratedConstantCones
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceProducts
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.CechDecalage
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import all HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Iterated loop objects and sphere cotensors

Let `C` be an ∞-category with finite limits and `loopObject C : C_* ⟶ C_*` the loop functor of
`HigherToposTheory.Chapter7.EilenbergMacLaneDelooping`, the term of degree `1` of the Čech nerve of
`1 ⟶ x`. Its `n`-fold iterate is `iteratedLoopObject C hL n`. For a pointed object `1 ⟶ x` it is
compared with the evaluation `x ^ Sⁿ ⟶ x`, `Sⁿ = ∂Δ[n + 1]`, which is used in
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) of homotopy
groups.

- `isPullbackObject_comp_loopObject`: in `Fun(Z, C_*)`, the functor `Ω G` is the pullback `o ×_G o`,
  where `o` is a zero object. This is natural in all pointed objects at once (`G = 𝟙`).
- `nonempty_iso_iteratedLoopObject`: for a functor `G : Z ⟶ C_*`, the fibre `o ×_G G ^ Sⁿ` of the
  evaluation, formed in `Fun(Z, C_*)`, is equivalent to `Ωⁿ G`.
- `nonempty_iso_iteratedLoopObject_target`: the same in `Fun(Z, C)`: the pullback of the evaluation
  `x ^ Sⁿ ⟶ x` along the base points `1 ⟶ x` is the underlying object of `Ωⁿ G`. The evaluation can
  be taken at any vertex of the sphere.

The proof is an induction on `n`. The sphere `∂Δ[n + 2]` is weakly equivalent to the join of two
points with `∂Δ[n + 1]` (`weakEquivalence_twoPointsJoinToSphere`). So for an object `v` with
constant map `δ : v ⟶ v ^ Sⁿ`, the object `v ^ Sⁿ⁺¹` is the pullback of `δ` along `δ`
(`IsConstantConeMorphism.exists_isPullbackSquare_suspension`). In an ∞-category with a zero object
`o` this gives `o ×_v v ^ Sⁿ⁺¹ = o ×_F o` for the fibre `F = o ×_v v ^ Sⁿ`, because the map `o ⟶ F`
is unique (`nonempty_iso_fibre_sphereEvaluation`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  toKanHomotopyCategory prefixPointJoinBoundaryToBoundary prefixPointJoinBoundary_isPushout
  prefixPointJoinStdIso prefixPointJoinStdIso_base pointCotensorNatIso pointCotensorNatIso_hom_app)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Suspension

/-- The join of two points with `T` is the pushout of two cones on `T`. -/
private theorem isPushout_twoPoints_simplicialJoin (T : SSet.{u}) :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) T) (simplicialJoinInr (Δ[0] : SSet.{u}) T)
      (simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ×ₘ 𝟙 T)) := by
  let P : SSet.{u} := Δ[0]
  let I : SSet.{u} := ⊥_ SSet.{u}
  have hP {A : SSet.{u}} (f : P ⟶ A) : Mono f :=
    mono_of_mono_fac
      (stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _))
  have hI {A : SSet.{u}} (f : I ⟶ A) : Mono f := by
    rw [show f = initial.to A from initialIsInitial.hom_ext _ _]
    infer_instance
  have := hP (coprod.inl : P ⟶ twoPoints)
  have := hP (coprod.inr : P ⟶ twoPoints)
  have := hI (initial.to P ≫ (coprod.inl : P ⟶ twoPoints))
  have w : CommSq (initial.to P) (initial.to P) (coprod.inl : P ⟶ twoPoints) coprod.inr :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hsup : SSet.Subcomplex.range (coprod.inl : P ⟶ twoPoints) ⊔
      SSet.Subcomplex.range (coprod.inr : P ⟶ twoPoints) = ⊤ := by
    let W := SSet.Subcomplex.range (coprod.inl : P ⟶ twoPoints) ⊔
      SSet.Subcomplex.range (coprod.inr : P ⟶ twoPoints)
    let s : twoPoints ⟶ (W : SSet.{u}) := coprod.desc
      (W.lift (coprod.inl : P ⟶ twoPoints) le_sup_left)
      (W.lift (coprod.inr : P ⟶ twoPoints) le_sup_right)
    have hs : s ≫ W.ι = 𝟙 _ := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, Subcomplex.lift_ι, Category.comp_id]
      · rw [coprod.inr_desc_assoc, Subcomplex.lift_ι, Category.comp_id]
    refine top_le_iff.1 fun d z _ ↦ ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) z
    have h' : (s.app d z).1 = z := h
    exact h' ▸ (s.app d z).2
  have hinf : SSet.Subcomplex.range (coprod.inl : P ⟶ twoPoints) ⊓
      SSet.Subcomplex.range (coprod.inr : P ⟶ twoPoints) =
        SSet.Subcomplex.range (initial.to P ≫ (coprod.inl : P ⟶ twoPoints)) := by
    refine le_antisymm (fun d z hz ↦ ?_) (le_inf ?_ ?_)
    · obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hz
      let f : twoPoints ⟶ (Δ[1] : SSet.{u}) := coprod.desc
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      have h := congrArg (f.app d) hb
      have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : P ⟶ (Δ[1] : SSet.{u}))) d) a
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : P ⟶ (Δ[1] : SSet.{u}))) d) b
      have h₂ := (h₁.symm.trans h).trans h₀
      have h₃ := congrArg (fun x : (Δ[1] : SSet.{u}).obj d ↦ stdSimplex.objEquiv x) h₂
      have h₄ := congrArg (fun x ↦ x.toOrderHom 0) h₃
      exact absurd h₄ (by change ¬ ((1 : Fin 2) = 0); decide)
    · rintro d _ ⟨a, rfl⟩
      exact ⟨(initial.to P).app d a, rfl⟩
    · rw [w.w]
      rintro d _ ⟨a, rfl⟩
      exact ⟨(initial.to P).app d a, rfl⟩
  have hpo := isPushout_simplicialJoin_whiskerRight w hsup hinf T
  let e := simplicialJoinLeftUnitIso (E := I) initialIsInitial T
  have he : e.hom ≫ simplicialJoinBifunctor.map (initial.to P ×ₘ 𝟙 T) = simplicialJoinInr P T := by
    rw [simplicialJoinLeftUnitIso_hom, simplicialJoinInr_naturality, Category.id_comp]
  exact hpo.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, ← he, Iso.symm_hom, Iso.inv_hom_id_assoc])
    (by rw [Iso.refl_hom, Category.comp_id, ← he, Iso.symm_hom, Iso.inv_hom_id_assoc])
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private theorem isWeaklyContractible_leftCone (K : SSet.{u}) :
    IsWeaklyContractible (simplicialJoin (Δ[0] : SSet.{u}) K) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
        (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K)))).1
          (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- The left cone on a simplex. -/
private def leftConeStdIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≅ Δ[n + 1] :=
  prefixPointJoinStdIso n

/-- The cone on a sphere collapses to the simplex which it bounds. -/
private def collapseLeftCone (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
    (leftConeStdIso n).hom ≫ stdSimplex.σ (0 : Fin (n + 1))

private theorem inr_collapseLeftCone (n : ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ collapseLeftCone n =
      (SSet.boundary n).ι := by
  have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (leftConeStdIso n).hom =
      stdSimplex.δ (0 : Fin (n + 2)) := prefixPointJoinStdIso_base n
  rw [collapseLeftCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), h]
  have h' : stdSimplex.δ (0 : Fin (n + 2)) ≫ stdSimplex.σ (0 : Fin (n + 1)) =
      𝟙 (Δ[n] : SSet.{u}) := stdSimplex.δ_comp_σ_self (i := (0 : Fin (n + 1)))
  rw [h', Category.comp_id]

private theorem weakEquivalence_collapseLeftCone (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (collapseLeftCone.{u} n)) := by
  have h₁ := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
    (isWeaklyContractible_leftCone (∂Δ[n] : SSet.{u}))
  have h₂ := (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
    (isWeaklyContractible_stdSimplex.{u} ⦋n⦌)
  have h := congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext
    (collapseLeftCone.{u} n ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _))
  rw [Functor.map_comp] at h
  have : IsIso (toKanHomotopyCategory.map (collapseLeftCone.{u} n) ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from _)) := h ▸ h₁
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from _))

private theorem leftSphere_square (n : ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ prefixPointJoinBoundaryToBoundary n =
      simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ collapseLeftCone n ≫
        SSet.boundary.ι (0 : Fin (n + 2)) := by
  rw [← Category.assoc (simplicialJoinInr _ _) (collapseLeftCone n), inr_collapseLeftCone]
  exact (prefixPointJoinBoundary_isPushout n).w

/-- The join of two points with the boundary of a simplex, the unreduced suspension, maps to the
next boundary. The version with the two points on the right is `joinTwoPointsToSphere`. -/
def twoPointsJoinToSphere (n : ℕ) :
    simplicialJoin twoPoints (∂Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  (isPushout_twoPoints_simplicialJoin (∂Δ[n] : SSet.{u})).desc
    (prefixPointJoinBoundaryToBoundary n) (collapseLeftCone n ≫ SSet.boundary.ι (0 : Fin (n + 2)))
    (leftSphere_square n)

/-- The join of two points with the boundary of a simplex is weakly equivalent to the next
boundary. For `n = 0` the boundary is empty. -/
theorem weakEquivalence_twoPointsJoinToSphere (n : ℕ) :
    simplicialGeometricWeakEquivalences (twoPointsJoinToSphere.{u} n) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have h := isPushout_twoPoints_simplicialJoin (∂Δ[n] : SSet.{u})
  have hc := weakEquivalence_collapseLeftCone.{u} n
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u})
      (∂Δ[n] : SSet.{u})) := LeanFormalizations.Quasicategories.mono_inr _ _
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u})) := this
  have hid (X : SSet.{u}) : IsIso (toKanHomotopyCategory.map (𝟙 X)) := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  refine LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_isPushout h
    (prefixPointJoinBoundary_isPushout n) (𝟙 _) (𝟙 _) (collapseLeftCone n) _ ?_ ?_ ?_ ?_
    (hid _) (hid _) hc
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (inr_collapseLeftCone n).trans (Category.id_comp _).symm
  · exact (h.inl_desc _ _ _).trans (Category.id_comp _).symm
  · exact h.inr_desc _ _ _

end Suspension

section CotensorEvaluation

variable {D S S' T : SSet.{u}}

/-- The edge `e : a ⟶ v` is the evaluation `v ^ S ⟶ v` of a cotensor of `v` at the vertex `k` of
the shape `S`: there is a limit cone on the constant diagram at `v` of shape `S` with cone point `a`
and leg `e` at `k`. -/
@[expose] def IsCotensorEvaluation (k : S _⦋0⦌) {a v : D _⦋0⦌} (e : Edge a v) : Prop :=
  ∃ q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D, simplicialJoinInr _ _ ≫ q = SSet.const v ∧
    IsLimitDiagram q ∧ SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q

/-- Restriction of the shape along a weak equivalence. -/
theorem IsCotensorEvaluation.precomp [D.Quasicategory] {g : S' ⟶ S} {k : S' _⦋0⦌}
    {a v : D _⦋0⦌} {e : Edge a v} (he : IsCotensorEvaluation (g.app (op ⦋0⦌) k) e)
    (hg : simplicialGeometricWeakEquivalences g) : IsCotensorEvaluation k e := by
  obtain ⟨q, hq, hlim, he⟩ := he
  refine ⟨_, ?_, hlim.precomp_of_weakEquivalence hq g hg, he.trans ?_⟩
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const]
  · rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
      Category.id_comp, SSet.const_comp]

/-- **The cotensor by a suspension.** Let `a = v ^ T` with the constant map `δ : v ⟶ a`. The
cotensor by the join of two points with `T` is the self-product of `v` over `a`:
```
v ^ (S⁰ ⋆ T) ⟶ v
      |          | δ
      v     ⟶   a
           δ
```
The left side is the evaluation at the first of the two points. -/
theorem IsConstantConeMorphism.exists_isPullbackSquare_suspension [D.Quasicategory] {v : D _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ D} {κ : simplicialJoin (Δ[1] : SSet.{u}) T ⟶ D}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoPoints T) ⟶ D,
      simplicialJoinInr _ _ ≫ R = SSet.const v ∧ IsLimitDiagram R) :
    ∃ (b : D _⦋0⦌) (e e' : Edge b v) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D),
      IsPullbackSquare σ ∧ IsSquareWithSides σ e e' h.apexEdge h.apexEdge ∧
        IsCotensorEvaluation ((simplicialJoinInl twoPoints T).app (op ⦋0⦌)
          (SSet.yonedaEquiv coprod.inl)) e := by
  obtain ⟨q', κ', h', R, ρ, hρ, hq', hRlim, -, hκ'⟩ := h.exists_iterated_restrict hlim hR
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ q)
  let k : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inl
  let k' : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inr
  have hk : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inl := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hk' : (SSet.const k' : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inr := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨ev, hev⟩ := exists_edge_cotensorEvaluation q' h'.inr_comp_target k
  obtain ⟨ev', hev'⟩ := exists_edge_cotensorEvaluation q' h'.inr_comp_target k'
  obtain ⟨σ, hσ, hsq⟩ := hq'.exists_isPullbackSquare_twoPoints h'.inr_comp_target
    (hk ▸ hev) (hk' ▸ hev')
  have hv := simplicialOvercategoryProjection_overcategoryVertex h.apexEdge
  have hδ : h.apexEdge.edge = (overVertexEdgeStruct a (overcategoryVertex h.apexEdge)).edge :=
    (overVertexEdgeStruct_overcategoryVertex _).symm
  have hR' : q' ≫ simplicialOvercategoryProjection _ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl twoPoints T) ≫ R := by
    rw [← h'.target, ← hρ.target, Category.assoc, hκ', ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp]
    simp only [Category.id_comp, Category.comp_id]
  refine ⟨_, (ev.map (simplicialOvercategoryProjection _)).ofEq rfl hv,
    (ev'.map (simplicialOvercategoryProjection _)).ofEq rfl hv, σ, hσ,
    hsq.of_edge_eq rfl rfl hδ hδ, R, hρ.inr_comp_target, hRlim, ?_⟩
  change SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection _).app _ ev.edge) = _
  rw [← SSet.yonedaEquiv_symm_comp, hev, Category.assoc, Category.assoc, hR',
    ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
    Category.id_comp, SSet.const_comp]

end CotensorEvaluation

section Loops

variable {D : SSet.{u}} [D.Quasicategory]

private theorem exists_edge_homMk' {x y : D _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- Pasting for pullback objects. -/
private theorem IsPullbackSquare.isPullbackObject_paste {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : D _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc') :
    IsPullbackObject (homMk ac ≫ homMk cc) (homMk bc') x := by
  obtain ⟨ac', hac⟩ := exists_edge_homMk' (homMk ac ≫ homMk cc)
  obtain ⟨s, xb', hs, h⟩ := hs₁.exists_paste hs₂ h₁ h₂ hac.symm
  exact hac ▸ hs.isPullbackObject h

/-- An initial object has a unique class of morphisms to every object. -/
theorem subsingleton_homotopyCategory_hom_of_isInitial {o : D _⦋0⦌}
    (ho : LeanFormalizations.Quasicategories.IsInitial D o) (x : D _⦋0⦌) :
    Subsingleton (HomotopyCategory.mk o ⟶ HomotopyCategory.mk x) :=
  ((SimplicialMap.isHInitial_iff_isInitial o).2 ho).isInitial_homotopyCategory.elim
    fun t ↦ ⟨t.hom_ext⟩

/-- **The fibre of the cotensor by a suspension.** Let `δ : v ⟶ a` be a section of `p : a ⟶ v`, let
`b = v ×_a v`, with first projection `e : b ⟶ v`, and let `o` be an object with a unique class of
morphisms to each object. If `f` is the fibre of `p` over `z : o ⟶ v`, then the fibre of `e` over
`z` is the loop object `o ×_f o` of `f`. -/
private theorem isPullbackObject_fibre_suspension
    (hD : IsCartesianFibration (arrowEndpoint D 1)) {o v a b f g : D _⦋0⦌}
    (ho : ∀ x : D _⦋0⦌, Subsingleton (HomotopyCategory.mk o ⟶ HomotopyCategory.mk x))
    {δ : Edge v a} {p : Edge a v} (hδ : homMk δ ≫ homMk p = 𝟙 _)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hσ : IsPullbackSquare σ) {e e' : Edge b v}
    (h : IsSquareWithSides σ e e' δ δ) (z : HomotopyCategory.mk o ⟶ HomotopyCategory.mk v)
    (hf : IsPullbackObject z (homMk p) f) (hg : IsPullbackObject z (homMk e) g)
    (φ ψ : HomotopyCategory.mk o ⟶ HomotopyCategory.mk f) {l : D _⦋0⦌}
    (hl : IsPullbackObject φ ψ l) : Nonempty (HomotopyCategory.mk g ≅ HomotopyCategory.mk l) := by
  obtain ⟨s₁, fo, j, zo, p', hs₁, h₁, hz, hp⟩ := hf
  -- `r` is the pullback of `δ` along `j : f ⟶ a`, and `r ⟶ f ⟶ o` is an equivalence.
  obtain ⟨r, rv, rf, s₂, hs₂, h₂⟩ := exists_isPullbackSquare_isSquareWithSides hD δ j
  have hr : IsIso (homMk rf ≫ homMk fo) :=
    hs₂.isIso_homMk_comp ((isPullbackSquare_swap s₁).2 hs₁) h₂ h₁.swapSelfProduct (by
      rw [hp, hδ]; infer_instance)
  -- The pullback `w` of `r ⟶ f` along `o ⟶ f` is the fibre of `e`.
  obtain ⟨q, hq⟩ := exists_edge_homMk' φ
  obtain ⟨w, wo, wr, s₃, hs₃, h₃⟩ := exists_isPullbackSquare_isSquareWithSides hD q rf
  have hw : IsPullbackObject (homMk q ≫ homMk j) (homMk δ) w :=
    hs₃.isPullbackObject_paste ((isPullbackSquare_swap s₂).2 hs₂) h₃ h₂.swapSelfProduct
  have hg' : IsPullbackObject (z ≫ homMk δ) (homMk δ) g := by
    obtain ⟨z', hz'⟩ := exists_edge_homMk' z
    obtain ⟨s₄, go, gb, hs₄, h₄⟩ := hg.exists_square (𝟙 _) z' e (by rw [hz', Category.comp_id])
      (Category.comp_id _).symm
    have hb : IsPullbackObject (homMk z' ≫ homMk δ) (homMk δ) g := by
      have := hs₄.isPullbackObject_paste hσ h₄ h
      exact this
    rwa [hz'] at hb
  have hw' : IsPullbackObject φ ψ w := by
    have hχ := ((hs₃.isPullbackObject h₃).symm.isIso_comp (inv (homMk rf ≫ homMk fo))).symm
    rw [(ho f).elim (inv (homMk rf ≫ homMk fo) ≫ homMk rf) ψ, hq] at hχ
    exact hχ
  rw [(ho a).elim (homMk q ≫ homMk j) (z ≫ homMk δ)] at hw
  obtain ⟨i⟩ := hg'.nonempty_iso hw
  obtain ⟨i'⟩ := hw'.nonempty_iso hl
  exact ⟨i ≪≫ i'⟩

end Loops

section Spheres

variable {D : SSet.{u}} [D.Quasicategory]

/-- The base point of the sphere `∂Δ[n + 1]` given by the first of the two suspension points. -/
def suspensionPoint (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  (twoPointsJoinToSphere n).app (op ⦋0⦌) ((simplicialJoinInl twoPoints (∂Δ[n] : SSet.{u})).app
    (op ⦋0⦌) (SSet.yonedaEquiv coprod.inl))

/-- Two evaluations of cotensors of `v` at the same vertex are equivalent over `v`. -/
theorem IsCotensorEvaluation.exists_iso {S : SSet.{u}} {k : S _⦋0⦌} {a a' v : D _⦋0⦌}
    {e : Edge a v} {e' : Edge a' v} (he : IsCotensorEvaluation k e)
    (he' : IsCotensorEvaluation k e') :
    ∃ i : HomotopyCategory.mk a ≅ HomotopyCategory.mk a', i.hom ≫ homMk e' = homMk e := by
  obtain ⟨q, hq, hlim, he⟩ := he
  obtain ⟨q', hq', hlim', he'⟩ := he'
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨κ', h'⟩ := hlim'.exists_isConstantConeMorphism hq'
  obtain ⟨i, -⟩ := h.exists_iso_constantPoint hlim h' hlim' k
  rw [cotensorEvaluation_eq_overcategoryVertex hq he,
    cotensorEvaluation_eq_overcategoryVertex hq' he'] at i
  exact ⟨⟨sliceSourceHom i.hom, sliceSourceHom i.inv,
    by rw [← sliceSourceHom_comp, i.hom_inv_id, sliceSourceHom_id],
    by rw [← sliceSourceHom_comp, i.inv_hom_id, sliceSourceHom_id]⟩,
    sliceSourceHom_comp_homMk i.hom⟩

private theorem isIso_of_isFinal {x y : D _⦋0⦌} (hx : IsFinal D x) (hy : IsFinal D y)
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : IsIso φ := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact ⟨t.from _, t.hom_ext _ _, t'.hom_ext _ _⟩

/-- **Fibres of sphere cotensors are iterated loop objects.** Let `o` be a zero object of `D`, let
`x₀, x₁, …` be objects such that `x_{n+1}` is the loop object `o ×_{x_n} o`. Then the fibre over `o`
of the evaluation `x₀ ^ Sⁿ ⟶ x₀` is equivalent to `x_n`. -/
theorem nonempty_iso_fibre_sphereEvaluation (hD : IsCartesianFibration (arrowEndpoint D 1))
    (hLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ D), ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q)
    {o y : D _⦋0⦌} (ho : IsZeroObject D o) (x : ℕ → D _⦋0⦌) (hy : x 0 = y)
    (hx : ∀ n, ∃ φ ψ : HomotopyCategory.mk o ⟶ HomotopyCategory.mk (x n),
      IsPullbackObject φ ψ (x (n + 1))) (n : ℕ) {a f : D _⦋0⦌} {p : Edge a y}
    (hp : IsCotensorEvaluation (suspensionPoint n) p)
    {z : HomotopyCategory.mk o ⟶ HomotopyCategory.mk y} (hf : IsPullbackObject z (homMk p) f) :
    Nonempty (HomotopyCategory.mk f ≅ HomotopyCategory.mk (x n)) := by
  subst hy
  have ho' := subsingleton_homotopyCategory_hom_of_isInitial ho.1
  -- The cotensor by `S⁰ ⋆ ∂Δ[n]` is the self-product of `x₀` over the cotensor by `∂Δ[n]`.
  have key {n : ℕ} {a f : D _⦋0⦌} {p : Edge a (x 0)}
      (hp : IsCotensorEvaluation (suspensionPoint n) p) (hf : IsPullbackObject z (homMk p) f) :
      ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ D)
        (κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ D)
        (h : IsConstantConeMorphism (x 0) q κ) (b : D _⦋0⦌) (e e' : Edge b (x 0))
        (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D), IsLimitDiagram q ∧ IsPullbackSquare σ ∧
          IsSquareWithSides σ e e' h.apexEdge h.apexEdge ∧ IsPullbackObject z (homMk e) f := by
    obtain ⟨q, hq, hlim⟩ := hLim (∂Δ[n] : SSet.{u}) (SSet.const (x 0))
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    have hp' := hp.precomp (weakEquivalence_twoPointsJoinToSphere n)
    obtain ⟨R, hR, hRlim, -⟩ := id hp'
    obtain ⟨b, e, e', σ, hσ, hsq, he⟩ := h.exists_isPullbackSquare_suspension hlim ⟨R, hR, hRlim⟩
    obtain ⟨i, hi⟩ := hp'.exists_iso he
    refine ⟨q, κ, h, b, e, e', σ, hlim, hσ, hsq, ?_⟩
    have := (hf.symm.isIso_comp i.inv).symm
    rwa [← hi, Iso.inv_hom_id_assoc] at this
  induction n generalizing a f with
  | zero =>
    obtain ⟨q, κ, h, b, e, e', σ, hlim, hσ, hsq, hf'⟩ := key hp hf
    have hI : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact SSet.Subcomplex.isInitialBot
    have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hI q).1 hlim
    obtain ⟨z', hz'⟩ := exists_edge_homMk' z
    obtain ⟨s, fo, fb, hs, h₁⟩ := hf'.exists_square (𝟙 _) z' e (by rw [hz', Category.comp_id])
      (Category.comp_id _).symm
    have := hs.isIso_homMk_comp hσ h₁ hsq (isIso_of_isFinal ho.2 hfin _)
    exact ⟨asIso (homMk fb ≫ homMk e')⟩
  | succ m ih =>
    obtain ⟨q, κ, h, b, e, e', σ, hlim, hσ, hsq, hf'⟩ := key hp hf
    obtain ⟨ev, hev⟩ := exists_edge_cotensorEvaluation q h.inr_comp_target (suspensionPoint m)
    obtain ⟨f', hf''⟩ := exists_isPullbackObject hD z (homMk ev)
    obtain ⟨i'⟩ := ih ⟨q, h.inr_comp_target, hlim, hev⟩ hf''
    obtain ⟨φ, ψ, hl⟩ := hx m
    exact isPullbackObject_fibre_suspension hD ho' (h.homMk_apexEdge_comp _ hev) hσ hsq z hf'' hf'
      _ _ (hl.comp_isIso i'.inv)

end Spheres


section LoopSquare

/-- The object `[0]` of `Δ₊ᵒᵖ`. -/
private abbrev augZero : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋0⦌))

private theorem augToZero_unique {a : AugmentedSimplexCategory}
    (f g : a ⟶ WithInitial.of ⦋0⦌) : f = g := by
  cases a with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of a =>
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

private def augToZero (a : AugmentedSimplexCategory) : a ⟶ WithInitial.of ⦋0⦌ :=
  match a with
  | WithInitial.star => WithInitial.starInitial.to _
  | WithInitial.of a => simplexToZero a

private theorem augZero_hom_ext {a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ}
    (f g : augZero ⟶ a) : f = g := by
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  exact augToZero_unique _ _

/-- The transformation `[0] ⟶ a` of endofunctors of `Δ₊ᵒᵖ`. -/
private def augFromZero : (Functor.const _).obj augZero.{u} ⟶
    𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ where
  app a := (AsSmall.up.map (augToZero (AsSmall.down.obj a.unop))).op
  naturality _ _ _ := augZero_hom_ext _ _

private def augFromZeroCurried : ULift.{u} (Fin 2) ⥤ ((AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤
    (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ augFromZero.{u}

private def augFromZeroMap : (Δ[1] : SSet.{u}) ⊗ augmentedSimplicialObjectIndex.{u} ⟶
    augmentedSimplicialObjectIndex.{u} :=
  ((stdSimplex.isoNerve.{u} 1).hom ▷ augmentedSimplicialObjectIndex.{u}) ≫
    nerveProdComparison _ _ ≫ nerveMap (Functor.uncurry.obj augFromZeroCurried.{u})

private theorem lift_const_comp_augFromZeroMap (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      augFromZeroMap.{u} = nerveMap (augFromZeroCurried.{u}.obj (ULift.up i)) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun k ↦ ?_) (fun a ha ↦ ?_)
  · rfl
  · have h1 : ∀ g : (ULift.up i : ULift.{u} (Fin 2)) ⟶ ULift.up i,
        augFromZeroCurried.{u}.map g = 𝟙 _ := fun g ↦ by
      rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    change (augFromZeroCurried.{u}.map (_ : ULift.up i ⟶ ULift.up i)).app _ ≫
      (augFromZeroCurried.{u}.obj (ULift.up i)).map _ = _
    erw [h1, NatTrans.id_app, Category.id_comp, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl

private theorem lift_const_zero_comp_augFromZeroMap :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      augFromZeroMap.{u} = SSet.const (augmentedSimplexVertex 0) := by
  rw [lift_const_comp_augFromZeroMap]
  rfl

private theorem lift_const_one_comp_augFromZeroMap :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 augmentedSimplicialObjectIndex.{u}) ≫
      augFromZeroMap.{u} = 𝟙 _ := by
  rw [lift_const_comp_augFromZeroMap]
  rfl

/-- The square `[1], [0], [0], [-1]` of `Δ₊ᵒᵖ`. -/
private def loopShape : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ augmentedSimplicialObjectIndex.{u} :=
  cechSquare (𝟙 _) 0

private theorem loopShape_comp {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C) :
    loopShape ≫ W = cechSquare W 0 := by
  rw [loopShape, cechSquare, cechSquare, ← uncurry_natural_right, Category.assoc]
  rfl

variable (C : SSet.{u}) [C.Quasicategory] (hL : GroupoidResolution.HasZeroTruncationLimits C)

/-- The Čech nerves of pointed objects. -/
private def pointedCechNerve :
    (pointedObjects C : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C :=
  (pointedObjects C).ι ≫ cechNerveFunctor C hL

/-- The square `([1], [0], [0], [-1])` of Čech nerves, pointed by the value at `[0]`. -/
private def loopFamilyArrow :
    (pointedObjects C : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (lift ((Δ[1] : SSet.{u}) ◁ (snd _ _ ≫ loopShape) ≫ augFromZeroMap) (snd _ _ ≫ fst _ _) ≫
    uncurry (pointedCechNerve C hL))


variable {C hL}

/-- The Čech nerve of a pointed object as an augmented simplicial object. -/
private abbrev cechNerveAt (hL : GroupoidResolution.HasZeroTruncationLimits C)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) : AugmentedSimplicialObjectIn C :=
  (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
    ((cechNerveFunctor C hL).app (op ⦋0⦌) v.1)

private theorem lift_const_comp_uncurry {A B Y : SSet.{u}} (g : A ⟶ (ihom B).obj Y) (a : A _⦋0⦌) :
    lift (𝟙 B) (SSet.const a) ≫ uncurry g =
      (functionSpaceVertexEquiv B Y).symm (g.app (op ⦋0⦌) a) := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B Y).surjective (g.app (op ⦋0⦌) a)
  rw [← hF, Equiv.symm_apply_apply]
  have h := SliceClassification.swapFamily_evaluation g a
  rw [← hF, Equiv.symm_apply_apply, SliceClassification.swapFamily, comp_evalAtVertex,
    uncurry_curry, ← Category.assoc, lift_braiding_hom] at h
  exact h

private theorem loopFamilyArrow_at (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    lift (SSet.const v) (𝟙 _) ≫ loopFamilyArrow C hL =
      curry (((Δ[1] : SSet.{u}) ◁ loopShape) ≫ augFromZeroMap ≫ cechNerveAt hL v) := by
  apply uncurry_injective
  have h := lift_const_comp_uncurry (pointedCechNerve C hL) v
  rw [uncurry_natural_left, loopFamilyArrow, uncurry_curry, uncurry_curry, cechNerveAt]
  change _ = _ ≫ _ ≫ (functionSpaceVertexEquiv _ C).symm
    ((pointedCechNerve C hL).app (op ⦋0⦌) v)
  rw [← h, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry (pointedCechNerve C hL)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift, lift_fst, Category.assoc, Category.comp_id]
    rw [← whiskerLeft_comp_assoc, lift_snd_assoc, Category.id_comp]
  · simp [SSet.comp_const]

private theorem loopFamilyArrow_vertex (b : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    lift (𝟙 _) (SSet.const b) ≫ loopFamilyArrow C hL =
      pointedCechNerve C hL ≫ (pre (lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (loopShape.app (op ⦋0⦌) b)) ≫ augFromZeroMap)).app C := by
  apply uncurry_injective
  rw [uncurry_natural_left, loopFamilyArrow, uncurry_curry, uncurry_pre_app, ← Category.assoc]
  refine congrArg (· ≫ uncurry (pointedCechNerve C hL)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift, lift_fst, whiskerRight_fst, ← Category.assoc]
    refine congrArg (· ≫ augFromZeroMap) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const, SSet.const_comp]
  · simp

private theorem comp_augFromZeroMap_zero {A : SSet.{u}} (f : A ⟶ augmentedSimplicialObjectIndex) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ ((Δ[1] : SSet.{u}) ◁ f) ≫
      augFromZeroMap = SSet.const (augmentedSimplexVertex 0) := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ ((Δ[1] : SSet.{u}) ◁ f) =
      f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, lift_const_zero_comp_augFromZeroMap, SSet.comp_const]

private theorem comp_augFromZeroMap_one {A : SSet.{u}} (f : A ⟶ augmentedSimplicialObjectIndex) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ ((Δ[1] : SSet.{u}) ◁ f) ≫
      augFromZeroMap = f := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ ((Δ[1] : SSet.{u}) ◁ f) =
      f ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, lift_const_one_comp_augFromZeroMap, Category.comp_id]

private theorem cechNerveAt_zero (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsFinal C ((cechNerveAt hL v).app (op ⦋0⦌) (augmentedSimplexVertex 0)) := by
  rw [IsCechNerveOf.app_augmentedSimplexVertex_zero (isCechNerveOf_cechNerveFunctor C hL v.1)]
  exact isFinal_pointedObjects_source v

private theorem const_app_zero_apply {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  have h := congrArg (SSet.yonedaEquiv (n := ⦋0⦌))
    (SSet.const_comp (X := Δ[0]) a (SSet.const b : A ⟶ B))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

private theorem loopFamilyArrow_range :
    Subcomplex.range (loopFamilyArrow C hL) ≤ pointedObjects C := by
  refine range_le_pointedObjects_of_vertices _ ?_
  rintro ⟨v, b⟩
  have h : (loopFamilyArrow C hL ≫ arrowEndpoint C 0).app (op ⦋0⦌) (v, b) =
      (lift (SSet.const v) (𝟙 _) ≫ loopFamilyArrow C hL ≫ arrowEndpoint C 0).app (op ⦋0⦌) b := by
    rw [NatTrans.comp_app (lift _ _), ConcreteCategory.comp_apply]
    refine congrArg _ (Prod.ext ?_ rfl)
    exact (const_app_zero_apply v b).symm
  rw [h, ← Category.assoc, loopFamilyArrow_at,
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  change IsFinal C ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    ((Δ[1] : SSet.{u}) ◁ loopShape) ≫ augFromZeroMap ≫ cechNerveAt hL v).app (op ⦋0⦌) b)
  rw [← Category.assoc (_ ◁ _), ← Category.assoc, comp_augFromZeroMap_zero]
  exact cechNerveAt_zero v

variable (C hL) in
/-- The square of pointed Čech nerves, as a family of functors. -/
private def loopFamily : (pointedObjects C : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶
    (pointedObjects C : SSet.{u}) :=
  Subcomplex.lift (loopFamilyArrow C hL) loopFamilyArrow_range

variable (C hL) in
/-- **The loop square.** A square of functors `C_* ⟶ C_*` with vertices `Ω`, two zero objects and
the identity. -/
def loopSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶
    (ihom (pointedObjects C : SSet.{u})).obj (pointedObjects C : SSet.{u}) :=
  curry (loopFamily C hL)

private theorem loopSquare_at (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    (loopSquare C hL ≫ evalAtVertex v _) ≫ (pointedObjects C).ι =
      curry (((Δ[1] : SSet.{u}) ◁ loopShape) ≫ augFromZeroMap ≫ cechNerveAt hL v) := by
  rw [comp_evalAtVertex, loopSquare, uncurry_curry, Category.assoc, loopFamily, Subcomplex.lift_ι,
    loopFamilyArrow_at]

omit [C.Quasicategory] in
private theorem yonedaEquiv_symm_edge_id (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

private theorem isPullbackSquare_const (x : C _⦋0⦌) :
    IsPullbackSquare (SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) := by
  have h : IsSquareWithSides (SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (Edge.id x) (Edge.id x)
      (Edge.id x) (Edge.id x) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [SSet.comp_const] <;>
      exact yonedaEquiv_symm_edge_id x
  refine h.isPullbackSquare_of_isIso ?_ ?_ <;> rw [HomotopyCategory.homMk_id] <;> infer_instance

private theorem isPullbackSquare_loopSquare_at (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsPullbackSquare (loopSquare C hL ≫ evalAtVertex v _) := by
  let C' := (ihom (Δ[1] : SSet.{u})).obj C
  have h : IsPullbackSquare ((loopSquare C hL ≫ evalAtVertex v _) ≫ (pointedObjects C).ι) := by
    rw [loopSquare_at]
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun t ↦ ?_
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [comp_evalAtVertex, uncurry_curry]
    have ht (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
    obtain rfl | rfl := ht t
    · rw [← Category.assoc (_ ◁ _), ← Category.assoc, comp_augFromZeroMap_zero, SSet.const_comp]
      exact isPullbackSquare_const _
    · rw [← Category.assoc (_ ◁ _), ← Category.assoc, comp_augFromZeroMap_one, loopShape_comp]
      exact isPullbackSquare_cechSquare (isCechNerveOf_cechNerveFunctor C hL v.1).1 0
  have hred (A : C'.Subcomplex) (P : ObjectProperty C'.HomotopyCategory)
      (hA : A = fullSubcategory C' P)
      (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u})) (hs : IsPullbackSquare (s ≫ A.ι)) :
      IsPullbackSquare s := by
    subst hA
    exact isLimitDiagram_of_fullSubcategory P _ hs
  exact hred _ _ (pointedObjects_eq_fullSubcategory C) _ h

/-- **The loop square is a pullback square of functors.** -/
theorem isPullbackSquare_loopSquare : IsPullbackSquare (loopSquare C hL) :=
  SliceClassification.isPullbackSquare_functor_of_pointwise isPullbackSquare_loopSquare_at

/-! #### The vertices of the loop square -/

private abbrev sqVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

private theorem lift_const_sqVertex (i j : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) =
      (SSet.const (sqVertex i j) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [SSet.const_comp, lift_fst]
    rfl
  · rw [SSet.const_comp, lift_snd]
    rfl

/-- The functor at a vertex of the loop square. -/
private theorem squareVertex_loopSquare (i j : Fin 2)
    (F : (pointedObjects C : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}))
    (hF : F ≫ (pointedObjects C).ι = pointedCechNerve C hL ≫ (pre (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (loopShape.app (op ⦋0⦌) (sqVertex i j))) ≫ augFromZeroMap)).app C) :
    squareVertex (loopSquare C hL) i j = functionSpaceVertexEquiv _ _ F := by
  have h : lift (𝟙 _) (SSet.const (sqVertex i j)) ≫ loopFamily C hL = F := by
    apply (cancel_mono (pointedObjects C).ι).1
    rw [hF, Category.assoc, loopFamily, Subcomplex.lift_ι, loopFamilyArrow_vertex]
  rw [squareVertex, lift_const_sqVertex, SSet.const_comp, SSet.yonedaEquiv_const, loopSquare,
    ← Equiv.symm_apply_eq, ← lift_const_comp_uncurry, uncurry_curry, h]

private theorem pre_comp_pre {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (Y : SSet.{u}) :
    (pre g).app Y ≫ (pre f).app Y = (pre (f ≫ g)).app Y := by
  rw [MonoidalClosed.pre_map]
  rfl

private theorem squareVertex_loopSquare_one_one :
    squareVertex (loopSquare C hL) 1 1 =
      functionSpaceVertexEquiv _ _ (𝟙 (pointedObjects C : SSet.{u})) := by
  refine squareVertex_loopSquare 1 1 _ ?_
  have h : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (loopShape.app (op ⦋0⦌) (sqVertex 1 1))) ≫
      augFromZeroMap = augmentationEdgeMap := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (augZero_hom_ext _ _)
  rw [h, pointedCechNerve, Category.assoc]
  change _ = _ ≫ _ ≫ cechAugmentationRestriction C
  rw [cechNerveFunctor_comp_augmentationRestriction, Category.comp_id, Category.id_comp]

private theorem comp_diagramEvaluation {B Y Z : SSet.{u}} (a : B _⦋0⦌) (g : Z ⟶ (ihom B).obj Y) :
    g ≫ diagramEvaluation (SSet.const a) Y = lift (SSet.const a) (𝟙 Z) ≫ uncurry g := by
  have h (g : Z ⟶ (ihom (Δ[0] : SSet.{u})).obj Y) : g ≫ pointCotensorNatIso.hom.app Y =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ uncurry g := by
    rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ (ihom.ev Δ[0]).app Y)
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd, Category.comp_id]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  rw [diagramEvaluation, ← Category.assoc, h, uncurry_pre_app, ← Category.assoc]
  refine congrArg (· ≫ uncurry g) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

omit [C.Quasicategory] in
private theorem simplicialObjectArrowSection_evaluation (a : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    simplicialObjectArrowSection C ≫ diagramEvaluation (SSet.const a) _ =
      (pre (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ simplexInitialNatMap)).app C := by
  rw [comp_diagramEvaluation, simplicialObjectArrowSection, uncurry_curry]
  apply uncurry_injective
  rw [← curry_natural_left, uncurry_curry, ← Category.id_comp ((pre _).app C), uncurry_pre_app,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry (𝟙 (simplicialObjectCategory C))) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ simplexInitialNatMap) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  · simp

/-- The object `[1]` of `Δᵒᵖ`. -/
private def degreeOne : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋1⦌))

omit [C.Quasicategory] in
private theorem simplicialObjectEvaluation_one (Y : SSet.{u}) :
    simplicialObjectEvaluation Y 1 = diagramEvaluation (SSet.const degreeOne) Y :=
  rfl

private theorem squareVertex_loopSquare_zero_zero :
    squareVertex (loopSquare C hL) 0 0 = functionSpaceVertexEquiv _ _ (loopObject C hL) := by
  refine squareVertex_loopSquare 0 0 _ ?_
  have h : (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const degreeOne) ≫
      simplexInitialNatMap) ≫
        simplicialObjectAugmentationInclusion =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (loopShape.app (op ⦋0⦌) (sqVertex 0 0))) ≫
        augFromZeroMap := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₁ rfl rfl (augZero_hom_ext _ _)
  rw [loopObject, loopGroupObject, simplicialObjectEvaluation_one, Category.assoc, Category.assoc,
    Category.assoc, diagramEvaluation_naturality, groupObjectsSection_ι_comp_map_ι_assoc,
    pointedCechGroupObject_ι_assoc, simplicialObjectArrowSection_evaluation,
    cechUnderlyingGroupoid, GroupoidResolution.forgetMap, Category.assoc, pre_comp_pre,
    pointedCechNerve, h, Category.assoc]

omit [C.Quasicategory] in
private theorem loopShape_sqVertex_one_zero :
    loopShape.app (op ⦋0⦌) (sqVertex 1 0) = augmentedSimplexVertex.{u} 0 :=
  ComposableArrows.ext₀ rfl

omit [C.Quasicategory] in
private theorem loopShape_sqVertex_zero_one :
    loopShape.app (op ⦋0⦌) (sqVertex 0 1) = augmentedSimplexVertex.{u} 0 :=
  ComposableArrows.ext₀ rfl

/-- Two of the vertices of the loop square are final objects. -/
private theorem isFinal_squareVertex_loopSquare {i j : Fin 2}
    (h : loopShape.app (op ⦋0⦌) (sqVertex i j) = augmentedSimplexVertex.{u} 0)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) : IsFinal (pointedObjects C : SSet.{u})
      ((evalAtVertex v _).app (op ⦋0⦌) (squareVertex (loopSquare C hL) i j)) := by
  have h₀ : (evalAtVertex v _).app (op ⦋0⦌) (squareVertex (loopSquare C hL) i j) =
      (loopSquare C hL ≫ evalAtVertex v _).app (op ⦋0⦌) (sqVertex i j) := by
    rw [squareVertex, lift_const_sqVertex, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have h₁ : (pointedObjectsTarget C).app (op ⦋0⦌)
      ((evalAtVertex v _).app (op ⦋0⦌) (squareVertex (loopSquare C hL) i j)) =
        (cechNerveAt hL v).app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
    have h₂ : (loopSquare C hL ≫ evalAtVertex v _) ≫ pointedObjectsTarget C =
        loopShape ≫ cechNerveAt hL v := by
      rw [pointedObjectsTarget, ← Category.assoc, loopSquare_at,
        LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ _ = _
      rw [← Category.assoc (_ ◁ _), ← Category.assoc, comp_augFromZeroMap_one]
    have h₃ := ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌)) (sqVertex i j)
    rw [NatTrans.comp_app, NatTrans.comp_app loopShape, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, h] at h₃
    rw [h₀, h₃]
  rw [isFinal_pointedObjects_iff, h₁]
  exact cechNerveAt_zero v

private theorem isInitial_functor_of_pointwise {T Y : SSet.{u}} [Y.Quasicategory]
    {o : ((ihom T).obj Y) _⦋0⦌} (h : ∀ t : T _⦋0⦌,
      LeanFormalizations.Quasicategories.IsInitial Y ((evalAtVertex t Y).app _ o)) :
    LeanFormalizations.Quasicategories.IsInitial ((ihom T).obj Y) o := by
  have key (X : SSet.{u}) (x : X _⦋0⦌) :
      IsColimitDiagram (SSet.const x : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X) ↔
        LeanFormalizations.Quasicategories.IsInitial X x := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial : Limits.IsInitial (⊥_ SSet.{u}))
      (SSet.const x : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X)).trans ?_
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have key' (t : T _⦋0⦌) : IsColimitDiagram ((SSet.const o : simplicialJoin (⊥_ SSet.{u})
      (Δ[0] : SSet.{u}) ⟶ (ihom T).obj Y) ≫ evalAtVertex t Y) := by
    rw [SSet.const_comp]
    exact (key _ _).2 (h t)
  rw [← key]
  exact (isColimitDiagram_functorSimplicialSet_iff _ fun t ↦
    ⟨_, (Category.assoc _ _ _).symm, key' t⟩).2 key'

private theorem squareVertex_comp_pre {Z : SSet.{u}} (G : Z ⟶ (pointedObjects C : SSet.{u}))
    (i j : Fin 2) : squareVertex (loopSquare C hL ≫ (pre G).app _) i j =
      ((pre G).app _).app (op ⦋0⦌) (squareVertex (loopSquare C hL) i j) := by
  rw [squareVertex, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem squareVertex_comp_pre_one_one {Z : SSet.{u}}
    (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    squareVertex (loopSquare C hL ≫ (pre G).app _) 1 1 = functionSpaceVertexEquiv Z _ G := by
  rw [squareVertex_comp_pre, squareVertex_loopSquare_one_one, functionSpaceVertexEquiv_pre,
    Category.comp_id]

private theorem isFinal_squareVertex_comp_pre {Z : SSet.{u}}
    (G : Z ⟶ (pointedObjects C : SSet.{u})) {i j : Fin 2}
    (h : loopShape.app (op ⦋0⦌) (sqVertex i j) = augmentedSimplexVertex.{u} 0) (z : Z _⦋0⦌) :
    IsFinal _ ((evalAtVertex z _).app (op ⦋0⦌)
      (squareVertex (loopSquare C hL ≫ (pre G).app _) i j)) := by
  have h' := ConcreteCategory.congr_hom (congr_app (SliceClassification.pre_evaluation
    (Z := (pointedObjects C : SSet.{u})) G z) (op ⦋0⦌)) (squareVertex (loopSquare C hL) i j)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h'
  rw [squareVertex_comp_pre, h']
  exact isFinal_squareVertex_loopSquare h _

private theorem isZeroObject_of_isFinal {D : SSet.{u}} [D.Quasicategory] {o x : D _⦋0⦌}
    (ho : IsZeroObject D o) (hx : IsFinal D x) : IsZeroObject D x := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal o).2 ho.2).isTerminal_homotopyCategory
  have := isIso_of_isFinal hx ho.2 (t.from _)
  have e : HomotopyCategory.mk x ≅ HomotopyCategory.mk o := asIso (t.from _)
  exact ⟨(SimplicialMap.isHInitial_iff_isInitial x).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2
      ((SimplicialMap.isHInitial_iff_isInitial o).2 ho.1)), hx⟩

private theorem isZeroObject_squareVertex_comp_pre (hC : AdmitsFiniteColimits C.op) {Z : SSet.{u}}
    (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    IsZeroObject _ (squareVertex (loopSquare C hL ≫ (pre G).app _) 1 0) := by
  obtain ⟨o, ho⟩ :=
    exists_isZeroObject_pointedObjects (exists_isFinal_of_admitsFiniteColimits_op hC)
  have h := isFinal_squareVertex_comp_pre (hL := hL) G loopShape_sqVertex_one_zero
  exact ⟨isInitial_functor_of_pointwise fun z ↦ (isZeroObject_of_isFinal ho (h z)).1,
    SliceClassification.isFinal_functor_of_pointwise h⟩

private theorem exists_isPullbackObject_of_isFinal {D : SSet.{u}} [D.Quasicategory]
    {o a b c c' x x' : D _⦋0⦌} (ho : IsFinal D o) (ha : IsFinal D a) (hb : IsFinal D b)
    (hx : x = x') (hc : c = c') {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
    {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (h : IsPullbackObject φ ψ x) :
    ∃ φ' ψ' : HomotopyCategory.mk o ⟶ HomotopyCategory.mk c', IsPullbackObject φ' ψ' x' := by
  subst hx hc
  obtain ⟨ta⟩ := ((SimplicialMap.isHFinal_iff_isFinal a).2 ha).isTerminal_homotopyCategory
  obtain ⟨tb⟩ := ((SimplicialMap.isHFinal_iff_isFinal b).2 hb).isTerminal_homotopyCategory
  have := isIso_of_isFinal ho ha (ta.from _)
  have := isIso_of_isFinal ho hb (tb.from _)
  exact ⟨_, _, ((h.isIso_comp (ta.from _)).symm.isIso_comp (tb.from _)).symm⟩

/-- **Loop objects of functors.** Let `o` be a zero object of `Fun(Z, C_*)`. For a functor
`G : Z ⟶ C_*`, the composite of `G` with `Ω` is the pullback `o ×_G o` in `Fun(Z, C_*)`. -/
theorem isPullbackObject_comp_loopObject {Z : SSet.{u}} (G : Z ⟶ (pointedObjects C : SSet.{u}))
    {o : ((ihom Z).obj (pointedObjects C : SSet.{u})) _⦋0⦌}
    (ho : IsZeroObject ((ihom Z).obj (pointedObjects C : SSet.{u})) o) :
    ∃ φ ψ : HomotopyCategory.mk o ⟶ HomotopyCategory.mk (functionSpaceVertexEquiv Z _ G),
      IsPullbackObject φ ψ (functionSpaceVertexEquiv Z _ (G ≫ loopObject C hL)) := by
  let s := loopSquare C hL ≫ (pre G).app _
  have hs : IsPullbackSquare s := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun z ↦ ?_
    rw [Category.assoc, SliceClassification.pre_evaluation]
    exact isPullbackSquare_loopSquare_at _
  have h₀ : squareVertex s 0 0 = functionSpaceVertexEquiv Z _ (G ≫ loopObject C hL) := by
    rw [squareVertex_comp_pre, squareVertex_loopSquare_zero_zero, functionSpaceVertexEquiv_pre]
  have hsq := hs.isPullbackObject (isSquareWithSides_square s)
  exact exists_isPullbackObject_of_isFinal ho.2
    (SliceClassification.isFinal_functor_of_pointwise
      (isFinal_squareVertex_comp_pre G loopShape_sqVertex_one_zero))
    (SliceClassification.isFinal_functor_of_pointwise
      (isFinal_squareVertex_comp_pre G loopShape_sqVertex_zero_one))
    h₀ (squareVertex_comp_pre_one_one G) hsq

end LoopSquare

section IteratedLoops

variable (C : SSet.{u}) [C.Quasicategory] (hL : GroupoidResolution.HasZeroTruncationLimits C)

/-- The iterated loop functor `Ωⁿ : C_* ⟶ C_*`. -/
@[expose] def iteratedLoopObject (n : ℕ) :
    (pointedObjects C : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
  Nat.rec (𝟙 _) (fun _ F ↦ loopObject C hL ≫ F) n

@[simp]
theorem iteratedLoopObject_zero : iteratedLoopObject C hL 0 = 𝟙 _ :=
  rfl

theorem iteratedLoopObject_succ (n : ℕ) :
    iteratedLoopObject C hL (n + 1) = loopObject C hL ≫ iteratedLoopObject C hL n :=
  rfl

theorem iteratedLoopObject_succ' (n : ℕ) :
    iteratedLoopObject C hL (n + 1) = iteratedLoopObject C hL n ≫ loopObject C hL := by
  induction n with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih => rw [iteratedLoopObject_succ, ih, ← Category.assoc, ← iteratedLoopObject_succ, ih]

variable {C}

/-- Finite limits in `Fun(Z, C_*)`. -/
private theorem exists_isLimitDiagram_functor_pointedObjects (hC : AdmitsFiniteColimits C.op)
    (Z K : SSet.{u}) [K.Finite] (d : K ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom Z).obj (pointedObjects C : SSet.{u}),
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨c, hc, hlim, -⟩ := exists_pointwiseLimitDiagram d fun z ↦
    exists_isLimitDiagram_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_pointedObjects hC) K (d ≫ evalAtVertex z _)
  exact ⟨c, hc, hlim⟩

private theorem isCartesianFibration_pointedObjects (hC : AdmitsFiniteColimits C.op) :
    IsCartesianFibration (arrowEndpoint (pointedObjects C : SSet.{u}) 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦ by
    obtain ⟨c, hc, hlim⟩ := exists_isLimitDiagram_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_pointedObjects hC) _ d
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨c, hc⟩,
      (isInfinityLimit_iff_isLimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

private theorem isCartesianFibration_functor_pointedObjects (hC : AdmitsFiniteColimits C.op)
    (Z : SSet.{u}) :
    IsCartesianFibration (arrowEndpoint ((ihom Z).obj (pointedObjects C : SSet.{u})) 1) :=
  SliceClassification.isCartesianFibration_arrowEndpoint_functor
    (isCartesianFibration_pointedObjects hC) Z

/-- **The iterated loop functor is the fibre of the sphere evaluation.** Let `G : Z ⟶ C_*` be a
functor, for example the identity of `C_*`, and let `o` be a zero object of the ∞-category
`D = Fun(Z, C_*)`. For the evaluation `p : G ^ Sⁿ ⟶ G` of the sphere cotensor of `G` in `D`, the
fibre `o ×_G G ^ Sⁿ` is equivalent in `D` to `G` followed by `Ωⁿ`. -/
theorem nonempty_iso_iteratedLoopObject (hC : AdmitsFiniteColimits C.op) (n : ℕ) {Z : SSet.{u}}
    (G : Z ⟶ (pointedObjects C : SSet.{u}))
    {o a f : ((ihom Z).obj (pointedObjects C : SSet.{u})) _⦋0⦌}
    (ho : IsZeroObject ((ihom Z).obj (pointedObjects C : SSet.{u})) o)
    {p : Edge a (functionSpaceVertexEquiv Z _ G)}
    (hp : IsCotensorEvaluation (suspensionPoint n) p)
    {z : HomotopyCategory.mk o ⟶ HomotopyCategory.mk (functionSpaceVertexEquiv Z _ G)}
    (hf : IsPullbackObject z (homMk p) f) : Nonempty (HomotopyCategory.mk f ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv Z _ (G ≫ iteratedLoopObject C hL n))) := by
  have hD := isCartesianFibration_functor_pointedObjects hC Z
  refine nonempty_iso_fibre_sphereEvaluation hD
    (fun K _ ↦ exists_isLimitDiagram_functor_pointedObjects hC Z K) ho
    (fun n ↦ functionSpaceVertexEquiv Z _ (G ≫ iteratedLoopObject C hL n))
    (by rw [iteratedLoopObject_zero, Category.comp_id]) (fun n ↦ ?_) n hp hf
  rw [iteratedLoopObject_succ', ← Category.assoc]
  exact isPullbackObject_comp_loopObject _ ho

end IteratedLoops

section Transfer

variable {D E : SSet.{u}}

/-- Functors which preserve the limit cones of shape `S` preserve the evaluations of cotensors. -/
theorem IsCotensorEvaluation.map {S : SSet.{u}} {k : S _⦋0⦌} {a v : D _⦋0⦌} {e : Edge a v}
    (he : IsCotensorEvaluation k e) (F : D ⟶ E)
    (hF : ∀ q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D, IsLimitDiagram q → IsLimitDiagram (q ≫ F)) :
    IsCotensorEvaluation k (e.map F) := by
  obtain ⟨q, hq, hlim, he⟩ := he
  refine ⟨q ≫ F, by rw [← Category.assoc, hq, SSet.const_comp], hF q hlim, ?_⟩
  change SSet.yonedaEquiv.symm (F.app _ e.edge) = _
  rw [← SSet.yonedaEquiv_symm_comp, he]
  simp only [Category.assoc]

variable [D.Quasicategory] [E.Quasicategory]

omit [D.Quasicategory] [E.Quasicategory] in
/-- Functors which preserve pullback squares preserve pullback objects. -/
theorem IsPullbackObject.map {a b c x : D _⦋0⦌} {e₁ : Edge a c} {e₂ : Edge b c}
    (h : IsPullbackObject (homMk e₁) (homMk e₂) x) (F : D ⟶ E)
    (hF : ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, IsPullbackSquare s → IsPullbackSquare (s ≫ F)) :
    IsPullbackObject (homMk (e₁.map F)) (homMk (e₂.map F)) (F.app (op ⦋0⦌) x) := by
  obtain ⟨s, xa, xb, ac, bc, hs, hsq, h₁, h₂⟩ := h
  have hside {a b : D _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨s ≫ F, xa.map F, xb.map F, ac.map F, bc.map F, hF s hs,
    ⟨hside hsq.left, hside hsq.top, hside hsq.bottom, hside hsq.right⟩,
    congrArg (mapHomotopyCategory F).map h₁, congrArg (mapHomotopyCategory F).map h₂⟩

/-- The evaluations of a sphere cotensor at two vertices of the sphere are equivalent. -/
theorem IsCotensorEvaluation.exists_iso_boundary {n : ℕ} {k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {a a' v : D _⦋0⦌} {e : Edge a v} {e' : Edge a' v} (he : IsCotensorEvaluation k e)
    (he' : IsCotensorEvaluation k' e') :
    ∃ i : HomotopyCategory.mk a ≅ HomotopyCategory.mk a', i.hom ≫ homMk e' = homMk e := by
  cases n with
  | zero =>
    obtain ⟨g, rfl⟩ := exists_iso_boundary_one k k'
    exact he.exists_iso (he'.precomp (simplicialGeometricWeakEquivalences.of_isIso _))
  | succ n =>
    have key {k k' : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌} (l : Edge k k') {a a' : D _⦋0⦌} {e : Edge a v}
        {e' : Edge a' v} (he : IsCotensorEvaluation k e) (he' : IsCotensorEvaluation k' e') :
        ∃ i : HomotopyCategory.mk a ≅ HomotopyCategory.mk a', i.hom ≫ homMk e' = homMk e := by
      obtain ⟨q, hq, hlim, he⟩ := he
      obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
      obtain ⟨e₁, he₁⟩ := exists_edge_cotensorEvaluation q hq k'
      obtain ⟨i, -⟩ := h.exists_iso_constantPoint_of_edge l
      rw [cotensorEvaluation_eq_overcategoryVertex hq he,
        cotensorEvaluation_eq_overcategoryVertex hq he₁] at i
      obtain ⟨j, hj⟩ := IsCotensorEvaluation.exists_iso ⟨q, hq, hlim, he₁⟩ he'
      let i' : HomotopyCategory.mk a ≅ _ := ⟨sliceSourceHom i.hom, sliceSourceHom i.inv,
        by rw [← sliceSourceHom_comp, i.hom_inv_id, sliceSourceHom_id],
        by rw [← sliceSourceHom_comp, i.inv_hom_id, sliceSourceHom_id]⟩
      refine ⟨i' ≪≫ j, ?_⟩
      rw [Iso.trans_hom, Category.assoc, hj]
      exact sliceSourceHom_comp_homMk i.hom
    obtain h | h := le_total (stdSimplex.obj₀Equiv k.1) (stdSimplex.obj₀Equiv k'.1)
    · obtain ⟨l⟩ := nonempty_edge_boundary k k' h
      exact key l he he'
    · obtain ⟨l⟩ := nonempty_edge_boundary k' k h
      obtain ⟨i, hi⟩ := key l he' he
      exact ⟨i.symm, by rw [← hi, Iso.symm_hom, Iso.inv_hom_id_assoc]⟩

omit [D.Quasicategory] in
/-- A functor which preserves pullbacks preserves the fibre of a cotensor evaluation of a sphere
cotensor. -/
private theorem nonempty_iso_fibre_map {n : ℕ} {k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    (F : D ⟶ E)
    (hF : ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, IsPullbackSquare s → IsPullbackSquare (s ≫ F))
    (hF' : ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ D,
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    {o g a f : D _⦋0⦌} {z : Edge o g} {p : Edge a g} (hp : IsCotensorEvaluation k p)
    (hf : IsPullbackObject (homMk z) (homMk p) f) {s t a' f' : E _⦋0⦌} {e : Edge s t}
    (he : (z.map F).edge = e.edge) {p' : Edge a' t} (hp' : IsCotensorEvaluation k' p')
    (hf' : IsPullbackObject (homMk e) (homMk p') f') :
    Nonempty (HomotopyCategory.mk f' ≅ HomotopyCategory.mk (F.app (op ⦋0⦌) f)) := by
  obtain rfl : F.app (op ⦋0⦌) o = s := by rw [← (z.map F).src_eq, he, e.src_eq]
  obtain rfl : F.app (op ⦋0⦌) g = t := by rw [← (z.map F).tgt_eq, he, e.tgt_eq]
  obtain rfl : z.map F = e := Edge.ext he
  obtain ⟨i, hi⟩ := (hp.map F hF').exists_iso_boundary hp'
  have h := (hf.map F hF).symm.isIso_comp i.inv
  rw [← hi, Iso.inv_hom_id_assoc] at h
  exact hf'.nonempty_iso h.symm

end Transfer

section BasePoint

variable {C : SSet.{u}} {Z : SSet.{u}}

/-- For a functor `G : Z ⟶ C_*`, `G(z) = (1 ⟶ x(z))`, this is the natural transformation of the
base points `1 ⟶ x(z)`, a morphism of the ∞-category `Fun(Z, C)`. -/
@[expose] def basePointEdge (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    Edge (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))
      (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)) :=
  have key (i : Fin 2) (f : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (hf : f = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
      SSet.yonedaEquiv (f ≫ SliceClassification.swapFamily (G ≫ (pointedObjects C).ι)) =
        functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C i) := by
    rw [hf, SSet.const_comp, SSet.yonedaEquiv_const, SliceClassification.swapFamily_app,
      Category.assoc]
    rfl
  Edge.mk (SSet.yonedaEquiv (SliceClassification.swapFamily (G ≫ (pointedObjects C).ι)))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact key 0 _ stdSimplex.δ_one_eq_const)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact key 1 _ stdSimplex.δ_zero_eq_const)

variable [C.Quasicategory] {hL : GroupoidResolution.HasZeroTruncationLimits C}

/-- The side `0 ⟶ id` of the loop square is the transformation of base points. -/
private theorem loopSquare_side :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ loopSquare C hL ≫
      (ihom (pointedObjects C : SSet.{u})).map (pointedObjectsTarget C) =
        SliceClassification.swapFamily (pointedObjects C).ι := by
  have hshape : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ loopShape =
      augmentationEdgeMap := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl (augZero_hom_ext _ _)
  have h₁ : loopFamily C hL ≫ pointedObjectsTarget C =
      lift (snd _ _ ≫ loopShape) (fst _ _) ≫ uncurry (pointedCechNerve C hL) := by
    rw [pointedObjectsTarget, ← Category.assoc, loopFamily, Subcomplex.lift_ι, loopFamilyArrow,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ _ = _
    rw [← Category.assoc]
    refine congrArg (· ≫ uncurry (pointedCechNerve C hL)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, comp_augFromZeroMap_one]
    · simp
  apply uncurry_injective
  rw [loopSquare, ← curry_natural_right, h₁, ← curry_natural_left, uncurry_curry,
    SliceClassification.swapFamily, uncurry_curry]
  have h₂ : (pointedCechNerve C hL) ≫ (pre augmentationEdgeMap.{u}).app C =
      (pointedObjects C).ι := by
    rw [pointedCechNerve, Category.assoc]
    change _ ≫ _ ≫ cechAugmentationRestriction C = _
    rw [cechNerveFunctor_comp_augmentationRestriction, Category.comp_id]
  rw [← h₂, uncurry_pre_app, ← hshape, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry (pointedCechNerve C hL)) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Postcomposition with `C_* ⟶ C` preserves pullback squares of functors. -/
private theorem isPullbackSquare_comp_map_target (hC : AdmitsFiniteColimits C.op)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})}
    (hs : IsPullbackSquare s) : IsPullbackSquare (s ≫ (ihom Z).map (pointedObjectsTarget C)) := by
  refine SliceClassification.isPullbackSquare_functor_of_pointwise fun z ↦ ?_
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
  exact (isLeftExact_pointedObjectsTarget hC).isPullbackSquare_comp _
    (SliceClassification.isPullbackSquare_evaluation
      (isCartesianFibration_pointedObjects hC) hs z)

/-- Postcomposition with `C_* ⟶ C` preserves finite limits of functors. -/
private theorem isLimitDiagram_comp_map_target (hC : AdmitsFiniteColimits C.op)
    {K : SSet.{u}} [K.Finite]
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ (ihom Z).map (pointedObjectsTarget C)) := by
  refine isLimitDiagram_functor_of_pointwise _ fun z ↦ ?_
  have h := (isLimitDiagram_functor_iff q fun z ↦
    exists_isLimitDiagram_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_pointedObjects hC) K _).1 hq z
  have h' := isLimitDiagram_pointedObjectsTarget
    (exists_isLimitDiagram_of_admitsFiniteColimits_op hC K) _ h
  rwa [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc] at h'

/-- **The iterated loop functor and the evaluation of spheres.** Let `G : Z ⟶ C_*` be a functor,
`G(z) = (1 ⟶ x(z))`. In the ∞-category `Fun(Z, C)`, the pullback along the base points `1 ⟶ x` of
the evaluation `x ^ Sⁿ ⟶ x` is equivalent to the underlying object of `Ωⁿ G`. -/
theorem nonempty_iso_iteratedLoopObject_target (hC : AdmitsFiniteColimits C.op) (n : ℕ)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {a f : ((ihom Z).obj C) _⦋0⦌}
    {p : Edge a (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C))}
    (hp : IsCotensorEvaluation k p) (hf : IsPullbackObject (homMk (basePointEdge G)) (homMk p) f) :
    Nonempty (HomotopyCategory.mk f ≅ HomotopyCategory.mk
      (functionSpaceVertexEquiv Z C (G ≫ iteratedLoopObject C hL n ≫ pointedObjectsTarget C))) := by
  let P := (ihom Z).map (pointedObjectsTarget C)
  let s := loopSquare C hL ≫ (pre G).app _
  have h₁ : squareVertex s 1 1 = functionSpaceVertexEquiv Z _ G := squareVertex_comp_pre_one_one G
  let z : Edge (squareVertex s 1 0) (functionSpaceVertexEquiv Z _ G) :=
    (cechSquareVertical s 1).ofEq rfl h₁
  have hz : (z.map P).edge = (basePointEdge G).edge := by
    change P.app (op ⦋1⦌) (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, ← SliceClassification.swapFamily_pre, ← loopSquare_side (hL := hL)]
    simp only [s, P, Category.assoc, NatTrans.naturality]
  have ho : IsZeroObject _ (squareVertex s 1 0) := isZeroObject_squareVertex_comp_pre hC G
  obtain ⟨q, hq, hlim⟩ := exists_isLimitDiagram_functor_pointedObjects hC Z
    (∂Δ[n + 1] : SSet.{u}) (SSet.const (functionSpaceVertexEquiv Z _ G))
  obtain ⟨p₁, hp₁⟩ := exists_edge_cotensorEvaluation q hq (suspensionPoint n)
  obtain ⟨f₁, hf₁⟩ := exists_isPullbackObject
    (isCartesianFibration_functor_pointedObjects hC Z) (homMk z) (homMk p₁)
  obtain ⟨i⟩ := nonempty_iso_iteratedLoopObject hL hC n G ho ⟨q, hq, hlim, hp₁⟩ hf₁
  obtain ⟨j⟩ := nonempty_iso_fibre_map P (fun _ ↦ isPullbackSquare_comp_map_target hC)
    (fun _ ↦ isLimitDiagram_comp_map_target hC) ⟨q, hq, hlim, hp₁⟩ hf₁ hz hp hf
  have i' := (mapHomotopyCategory P).mapIso i
  change HomotopyCategory.mk (P.app (op ⦋0⦌) f₁) ≅
    HomotopyCategory.mk (P.app (op ⦋0⦌) (functionSpaceVertexEquiv Z _ _)) at i'
  rw [functionSpaceVertexEquiv_post, Category.assoc] at i'
  exact ⟨j ≪≫ i'⟩

end BasePoint

end

end HigherToposTheory
