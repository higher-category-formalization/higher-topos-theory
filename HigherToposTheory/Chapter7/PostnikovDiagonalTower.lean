module

public import HigherToposTheory.Chapter7.PostnikovTowerLifts
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovTowerLimits
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# The diagonal tower of a limit tower

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the case `m > 0` of the claim "we can take `k = 0`" is deduced "by
applying the inductive hypothesis to the tower
`X(∞) → ⋯ → X(∞) ×_{X(1)} X(∞) → X(∞) ×_{X(0)} X(∞)`".

This file constructs that tower coherently and shows that it is a limit tower. The homotopy
`postnikovTopHomotopy : N(ℤ_{≥ 0}^∞)^op × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op` from the constant map at `∞` to the
identity gives, for a tower `F`, an edge `towerTopEdge F` from the constant tower at `F(∞)` to `F`
in the quasicategory `Fun(N(ℤ_{≥ 0}^∞)^op, X)` of towers. Its pullback along itself, computed
pointwise (HTT Corollary 5.1.2.3, `exists_pointwiseLimitDiagram`), is a tower `G` with
`G(a) = F(∞) ×_{F(a)} F(∞)`. Since limits commute with limits (HTT Lemma 5.5.2.3,
`isLimitDiagram_comp_of_pointwise`), `G` is a limit tower when `F` is: the constant tower is a limit
tower because `N(ℤ_{≥ 0})` is weakly contractible.

## Main results

* `postnikovTopHomotopy`: the homotopy from the constant map at `∞` to the identity.
* `towerTopEdge F`, `diagonalTowerCospan F`: the cospan `F(∞) ⟶ F ⟵ F(∞)` of towers.
* `diagonalTowerCospan_comp_evalAtVertex`: its value at `a` is the cospan
  `F(∞) ⟶ F(a) ⟵ F(∞)` of legs.
* `IsLimitTower.exists_diagonalTower`: the pointwise pullback is a limit tower.
* `IsLimitDiagram.exists_coneMorphism`: every cone maps to a limit cone over the same diagram.
* `IsLimitTower.exists_diagonalTower_leg`: the leg `G(∞) ⟶ G(0)` of the diagonal tower is equivalent
  to the diagonal `F(∞) ⟶ F(∞) ×_{F(0)} F(∞)`, presented as the edge between the cone points of a
  morphism `κ` from the constant cone at `F(∞)` to a pullback cone. The comparison uses the cone
  morphism in the quasicategory of towers from the constant tower to the diagonal tower: at `∞` it is
  an equivalence (both cones are limits of a cospan of identities), and at `0` it is `κ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_whiskerLeft lift_whiskerRight comp_lift)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerIndex)

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

/-- The functor `ℤ_{≥ 0}^∞ × [1] ⥤ ℤ_{≥ 0}^∞`, `(a, 0) ↦ a`, `(a, 1) ↦ ∞`. -/
def postnikovTopHomotopyFunctor : postnikovPoset.{u} × ULift.{u} (Fin 2) ⥤ postnikovPoset.{u} where
  obj p := if p.2.down = 0 then p.1 else ⊤
  map {p q} f := homOfLE (by
    have h₁ : p.1 ≤ q.1 := leOfHom f.1
    have h₂ : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
    change (if p.2.down = 0 then p.1 else ⊤) ≤ (if q.2.down = 0 then q.1 else ⊤)
    split_ifs with hp hq hq
    · exact h₁
    · exact le_top
    · exact absurd h₂ (by omega)
    · exact le_rfl)

/-- The homotopy `N(ℤ_{≥ 0}^∞) × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)` from the identity to the constant map at `∞`. -/
def postnikovNerveTopHomotopy : postnikovNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ postnikovNerve.{u} :=
  (postnikovNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso postnikovPoset.{u} (ULift.{u} (Fin 2))).inv ≫ nerveMap postnikovTopHomotopyFunctor

/-- `op(X ⊗ Y) ≅ Xᵒᵖ ⊗ Yᵒᵖ` (the identity on simplices). -/
private def opTensorIso' (X Y : SSet.{u}) : opFunctor.obj (X ⊗ Y) ≅ opFunctor.obj X ⊗ opFunctor.obj Y where
  hom := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `op(X ⊗ Δ¹) ≅ Xᵒᵖ ⊗ Δ¹`, reversing `Δ¹`. -/
private def opCylinderIso' (E : SSet.{u}) :
    opFunctor.obj (E ⊗ (Δ[1] : SSet.{u})) ≅ opFunctor.obj E ⊗ (Δ[1] : SSet.{u}) :=
  opTensorIso' E Δ[1] ≪≫ whiskerLeftIso (opFunctor.obj E) (stdSimplex.opIso.{u} ⦋1⦌)

/-- The homotopy `N(ℤ_{≥ 0}^∞)^op × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op` from the constant map at `∞` (at `0`)
to the identity (at `1`). -/
def postnikovTopHomotopy : postnikovIndex.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  (opCylinderIso' postnikovNerve.{u}).inv ≫ opFunctor.map postnikovNerveTopHomotopy

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- At the end `1` the homotopy is the identity. -/
theorem lift_const_one_comp_postnikovTopHomotopy :
    lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 1)) ≫ postnikovTopHomotopy.{u} =
      𝟙 postnikovIndex.{u} := by
  apply nerveOp_hom_ext_of_thin
  intro x
  rfl

/-- At the end `0` the homotopy is constant at `∞`. -/
theorem lift_const_zero_comp_postnikovTopHomotopy :
    lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) ≫ postnikovTopHomotopy.{u} =
      SSet.const postnikovTopVertex.{u} := by
  apply nerveOp_hom_ext_of_thin
  intro x
  apply ComposableArrows.ext₀
  rfl

/-- At a vertex `a` the homotopy is the edge `∞ → a`. -/
theorem lift_const_comp_postnikovTopHomotopy (a : postnikovPoset.{u}) :
    lift (SSet.const (postnikovIndexVertexOf a)) (𝟙 (Δ[1] : SSet.{u})) ≫ postnikovTopHomotopy.{u} =
      postnikovIndexEdge (le_top : a ≤ ⊤) := by
  apply nerveOp_hom_ext_of_thin
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  apply ComposableArrows.ext₀
  fin_cases i <;> rfl

/-- The edge `∞ → ∞` is degenerate. -/
theorem postnikovIndexEdge_top_top :
    postnikovIndexEdge (le_top : (⊤ : postnikovPoset.{u}) ≤ ⊤) = SSet.const postnikovTopVertex.{u} := by
  apply nerveOp_hom_ext_of_thin
  intro x
  apply ComposableArrows.ext₀
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

variable {X : SSet.{u}}

/-- The natural transformation from the constant tower at `F(∞)` to `F`, as an edge of the
quasicategory of towers. -/
def towerTopEdge (F : postnikovIndex.{u} ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X :=
  curry (postnikovTopHomotopy.{u} ≫ F)

/-- The cospan `F(∞) ⟶ F ⟵ F(∞)` of towers, with the constant tower at `F(∞)`. -/
def diagonalTowerCospan (F : postnikovIndex.{u} ⟶ X) :
    (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X :=
  Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ towerTopEdge F

theorem towerTopEdge_comp_evalAtVertex (F : postnikovIndex.{u} ⟶ X) (a : postnikovPoset.{u}) :
    towerTopEdge F ≫ evalAtVertex (postnikovIndexVertexOf a) X =
      postnikovIndexEdge (le_top : a ≤ ⊤) ≫ F := by
  rw [comp_evalAtVertex, towerTopEdge, uncurry_curry, ← Category.assoc,
    lift_const_comp_postnikovTopHomotopy]

theorem diagonalTowerCospan_comp_evalAtVertex (F : postnikovIndex.{u} ⟶ X)
    (a : postnikovPoset.{u}) :
    diagonalTowerCospan F ≫ evalAtVertex (postnikovIndexVertexOf a) X =
      Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ postnikovIndexEdge (le_top : a ≤ ⊤) ≫ F := by
  rw [diagonalTowerCospan, Category.assoc, Category.assoc, towerTopEdge_comp_evalAtVertex]

/-- The towers at the two ends of `towerTopEdge F`. -/
theorem functionSpaceVertexEquiv_symm_towerTopEdge (F : postnikovIndex.{u} ⟶ X) (i : Fin 2) :
    (functionSpaceVertexEquiv postnikovIndex.{u} X).symm ((towerTopEdge F).app (op ⦋0⦌) (iv i)) =
      if i = 0 then SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) else F := by
  rw [← slice_uncurry, towerTopEdge, uncurry_curry, ← Category.assoc]
  fin_cases i
  · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, lift_const_zero_comp_postnikovTopHomotopy,
      SSet.const_comp, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
  · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, lift_const_one_comp_postnikovTopHomotopy,
      Category.id_comp, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]

theorem isWeaklyContractible_pretowerIndex : IsWeaklyContractible pretowerIndex.{u} :=
  (isWeaklyContractible_op_iff _).2 (isWeaklyContractible_nerve_of_isInitial
    (c := (ULift.up 0 : ULift.{u} ℕ))
    (IsInitial.ofUnique _ (h := fun _ ↦ ⟨⟨homOfLE (ULift.up_le.2 (Nat.zero_le _))⟩,
      fun _ ↦ Subsingleton.elim _ _⟩)))

/-- The cone point of a pointwise limit cone over `diagonalTowerCospan F` is a limit tower. -/
private theorem isLimitTower_diagonalConePoint [X.Quasicategory] {F : postnikovIndex.{u} ⟶ X}
    (hF : IsLimitTower F)
    {c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X}
    (hc : simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F)
    (hpt : ∀ a, IsLimitDiagram (c ≫ evalAtVertex a X)) :
    IsLimitTower ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
      (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  unfold IsLimitTower towerCone
  refine isLimitDiagram_comp_of_pointwise towerLeftConeIso.{u}.hom c (fun x ↦ hpt _) (fun k ↦ ?_)
  have hk : c.app (op ⦋0⦌) (leftConeBaseVertex k) = (diagonalTowerCospan F).app (op ⦋0⦌) k :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) k) hc
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective
    ((stdSimplex.map (SimplexCategory.σ 0)).app (op ⦋0⦌) ((Λ[2, 2].ι).app (op ⦋0⦌) k))
  have hd : (diagonalTowerCospan F).app (op ⦋0⦌) k = (towerTopEdge F).app (op ⦋0⦌) (iv i) := by
    rw [hi]
    rfl
  rw [hk, hd, functionSpaceVertexEquiv_symm_towerTopEdge]
  split_ifs
  · exact (SSet.comp_const towerLeftConeIso.{u}.hom _).symm ▸
      isLimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_pretowerIndex _
  · exact hF

/-- **The diagonal tower.** Let `F` be a limit tower in a quasicategory with pullbacks. The
pullback `G = F(∞) ×_F F(∞)` of the natural transformation from the constant tower at `F(∞)` to
`F` along itself, computed pointwise, is a limit tower, with `G(a) = F(∞) ×_{F(a)} F(∞)`; in
particular `G(∞) ≃ F(∞)` (limits commute with limits, HTT Lemma 5.5.2.3). -/
theorem IsLimitTower.exists_diagonalTower [X.Quasicategory]
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    {F : postnikovIndex.{u} ⟶ X} (hF : IsLimitTower F) :
    ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X,
      simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F ∧
        (∀ a, IsLimitDiagram (c ≫ evalAtVertex a X)) ∧
          IsLimitTower ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
            (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  obtain ⟨c, hc, -, hpt⟩ := exists_pointwiseLimitDiagram (diagonalTowerCospan F)
    (fun a ↦ hpb _)
  exact ⟨c, hc, hpt, isLimitTower_diagonalConePoint hF hc hpt⟩

/-! ### The constant cone over the diagonal cospan and the comparison with the diagonal -/

/-- Maps to `Δ¹` agree if they agree on vertices. -/
private theorem stdSimplexOne_hom_ext {S : SSet.{u}} {f g : S ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ x : S _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 1).hom).1
  apply nerve_hom_ext_of_thin_apply
  intro x
  change (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) =
    (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (g.app (op ⦋0⦌) x)
  rw [h x]

/-- The map `Δ⁰ ⋆ Λ²₂ ⟶ Δ¹` sending the cone point and the vertices `0, 1` to `0` and the vertex
`2` to `1`. Composed with `towerTopEdge F`, it is the cone over `diagonalTowerCospan F` with cone
point the constant tower at `F(∞)` and identity legs. -/
def diagonalConeCollapse : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0))) ≫
    (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ 0)

theorem simplicialJoinInr_diagonalConeCollapse :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ diagonalConeCollapse.{u} =
      Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) := by
  rw [diagonalConeCollapse, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id, Category.comp_id]

theorem simplicialJoinInl_diagonalConeCollapse :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ diagonalConeCollapse.{u} =
      SSet.const (iv 0) := by
  rw [diagonalConeCollapse, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
  apply stdSimplexOne_hom_ext
  intro x
  obtain rfl : x = iv 0 := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- `Λ²₂` is weakly contractible. -/
theorem isWeaklyContractible_horn22 : IsWeaklyContractible (Λ[2, 2] : SSet.{u}) :=
  (isWeaklyContractible_iff_of_iso horn22IsoNerveCospan.{u}).2
    (isWeaklyContractible_nerve_of_isTerminal (c := (⟨⟨(1, 1), by decide⟩⟩ : CospanPoset.{u}))
      (IsTerminal.ofUnique _ (h := fun b ↦ ⟨⟨homOfLE (by
        obtain ⟨⟨⟨i, j⟩, _⟩⟩ := b
        exact ⟨Fin.le_last i, Fin.le_last j⟩)⟩, fun _ ↦ Subsingleton.elim _ _⟩)))

/-- **Maps into limit cones.** Every cone `q₀` maps to a limit cone `q` over the same diagram. -/
theorem IsLimitDiagram.exists_coneMorphism {C S : SSet.{u}} [C.Quasicategory]
    {q q₀ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (h : simplicialJoinInr _ _ ≫ q₀ = simplicialJoinInr _ _ ≫ q) :
    ∃ κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C,
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 S) ≫ κ = q₀ ∧
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 S) ≫ κ = q := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) S ≫ q
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let v₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨q₀, h⟩
  obtain ⟨e₁, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hlim v₀
  let e : Edge v₀ v := Edge.mk e₁ he₀ he₁
  have hK (i : Fin 2) (x : (simplicialOvercategory p) _⦋0⦌)
      (hx : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S) ≫
        (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val =
          (simplicialOvercategoryVertexEquiv p x).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hx,
      simplicialOvercategoryHomEquiv_naturality]
  exact ⟨_, (hK 1 v₀ e.δ_one_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply]),
    (hK 0 v e.δ_zero_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])⟩

private theorem lift_const_comp_uncurry {A W Y Z : SSet.{u}} (k : W ⟶ Y)
    (q : Y ⟶ (ihom A).obj Z) (y : W _⦋0⦌) :
    lift (𝟙 A) (SSet.const y) ≫ uncurry (k ≫ q) =
      lift (𝟙 A) (SSet.const (k.app (op ⦋0⦌) y)) ≫ uncurry q := by
  rw [uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.const_comp]

private theorem stdSimplex_δ_app (i : Fin 2) (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (stdSimplex.δ i).app (op ⦋0⦌) y = iv (if i = 0 then 1 else 0) := by
  obtain rfl : y = iv 0 := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  apply stdSimplex.ext
  intro j
  fin_cases j
  fin_cases i <;> rfl

private def sqEdge {f : (Δ[1] : SSet.{u}) ⟶ X} {a b : X _⦋0⦌} (ha : edgeVertex f 0 = a)
    (hb : edgeVertex f 1 = b) : Edge a b :=
  Edge.mk (SSet.yonedaEquiv f) ((edge_δ_one f).trans ha) ((edge_δ_zero f).trans hb)

private theorem yonedaEquiv_symm_sqEdge {f : (Δ[1] : SSet.{u}) ⟶ X} {a b : X _⦋0⦌}
    (ha : edgeVertex f 0 = a) (hb : edgeVertex f 1 = b) :
    SSet.yonedaEquiv.symm (sqEdge ha hb).edge = f :=
  Equiv.symm_apply_apply _ _

/-- **The base leg of the diagonal tower, for a given pointwise pullback.** Let `F` be a limit
tower and let `c` be a pointwise pullback cone over `F(∞) ⟶ F ⟵ F(∞)` in the quasicategory of
towers, with cone point the diagonal tower `G`. There is a morphism of cones `κ` from the constant
cone at `F(∞)` (with legs `F(∞) ⟶ F(0)`) to a pullback cone over `F(∞) ⟶ F(0) ⟵ F(∞)` such that
the edge between the cone points, the diagonal `F(∞) ⟶ F(∞) ×_{F(0)} F(∞)`, is equivalent to the
leg `G(∞) ⟶ G(0)`. -/
theorem IsLimitTower.exists_diagonalTower_leg_of_cone [X.Quasicategory]
    {F : postnikovIndex.{u} ⟶ X} (hF : IsLimitTower F)
    {c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X}
    (hc : simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F) (hlim : IsLimitDiagram c)
    (hpt : ∀ a, IsLimitDiagram (c ≫ evalAtVertex a X)) :
    ∃ κ : simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitTower ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
        (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
        diagonalConeCollapse.{u} ≫ postnikovTopToNatEdge.{u} 0 ≫ F ∧
      IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ) ∧
      simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
        Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ postnikovTopToNatEdge.{u} 0 ≫ F ∧
      AreHomotopic (simplicialJoinInl _ _ ≫ κ) (SSet.yonedaEquiv.symm (towerLeg
        ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
          (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) 0).edge) := by
  let G := (functionSpaceVertexEquiv postnikovIndex.{u} X).symm
    (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))
  let : ((ihom postnikovIndex.{u}).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ X
  let q₀ := diagonalConeCollapse.{u} ≫ towerTopEdge F
  obtain ⟨κ, hκ₁, hκ₀⟩ := hlim.exists_coneMorphism (q₀ := q₀) (by
    rw [← Category.assoc, simplicialJoinInr_diagonalConeCollapse, Category.assoc]
    exact hc.symm)
  have e0 : postnikovTopToNatEdge.{u} 0 =
      postnikovIndexEdge (le_top : ((ULift.up 0 : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤) := rfl
  refine ⟨κ ≫ evalAtVertex (postnikovNatVertex.{u} 0) X,
    isLimitTower_diagonalConePoint hF hc hpt, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hκ₁, Category.assoc, postnikovNatVertex,
      towerTopEdge_comp_evalAtVertex, e0]
  · rw [← Category.assoc, hκ₀]
    exact hpt _
  · have key : simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫ κ = diagonalTowerCospan F := by
      rw [hκ₀]
      exact hc
    exact (congrArg (· ≫ evalAtVertex (postnikovNatVertex.{u} 0) X) key).trans
      (by rw [postnikovNatVertex, diagonalTowerCospan_comp_evalAtVertex, e0])
  -- The square formed by the cone point edge of `κ` along the leg `∞ ⟶ 0`.
  let E := simplicialJoinInl (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ κ
  let e := postnikovTopToNatEdge.{u} 0
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := (e ▷ (Δ[1] : SSet.{u})) ≫ uncurry E
  have hrow (τ : Fin 2) : lift (𝟙 _) (SSet.const (iv τ)) ≫ s =
      e ≫ lift (𝟙 _) (SSet.const (iv τ)) ≫ uncurry E := by
    rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, Category.id_comp, comp_lift,
      Category.comp_id, SSet.comp_const]
  have hcol (t : Fin 2) : lift (SSet.const (iv t)) (𝟙 _) ≫ s =
      E ≫ evalAtVertex (e.app (op ⦋0⦌) (iv t)) X := by
    rw [comp_evalAtVertex, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have hpt0 : (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) (iv 0) =
      simplicialLeftConeVertex _ := (simplicialLeftConeVertex_eq _).symm
  -- The two ends of `E`.
  have hE (i : Fin 2) (q : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ _)
      (hq : simplicialJoinBifunctor.map (stdSimplex.δ (if i = 0 then 1 else 0) ×ₘ 𝟙 _) ≫ κ = q) :
      lift (𝟙 _) (SSet.const (iv i)) ≫ uncurry E =
        lift (𝟙 _) (SSet.const ((simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})).app
          (op ⦋0⦌) (iv 0))) ≫ uncurry q := by
    have h1 := lift_const_comp_uncurry (stdSimplex.δ (if i = 0 then 1 else 0)) E (iv 0)
    rw [stdSimplex_δ_app] at h1
    have hi : (if (if i = 0 then (1 : Fin 2) else 0) = 0 then (1 : Fin 2) else 0) = i := by
      fin_cases i <;> rfl
    rw [hi] at h1
    rw [← h1, ← lift_const_comp_uncurry
      (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) q (iv 0)]
    congr 2
    rw [← hq]
    exact (congrArg (· ≫ κ) (simplicialJoinInl_naturality _ (𝟙 (Λ[2, 2] : SSet.{u})))).symm
  have hleft : lift (𝟙 _) (SSet.const (iv 0)) ≫ uncurry E =
      SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) := by
    rw [hE 0 q₀ (by simpa using hκ₁), lift_const_comp_uncurry, towerTopEdge, uncurry_curry]
    have hv : diagonalConeCollapse.{u}.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) (iv 0)) = iv 0 :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) (iv 0)) simplicialJoinInl_diagonalConeCollapse
    rw [hv, ← Category.assoc, lift_const_zero_comp_postnikovTopHomotopy, SSet.const_comp]
  have hright : lift (𝟙 _) (SSet.const (iv 1)) ≫ uncurry E = G := by
    rw [hE 1 c (by simpa using hκ₀), hpt0]
    exact slice_uncurry c (simplicialLeftConeVertex _)
  -- The sides of the square.
  have hl : lift (𝟙 _) (SSet.const (iv 0)) ≫ s = SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) := by
    rw [hrow, hleft, SSet.comp_const]
  have hr : lift (𝟙 _) (SSet.const (iv 1)) ≫ s = SSet.yonedaEquiv.symm (towerLeg G 0).edge := by
    rw [hrow, hright, yonedaEquiv_symm_towerLeg_edge]
  have ht : lift (SSet.const (iv 0)) (𝟙 _) ≫ s = E ≫ evalAtVertex postnikovTopVertex.{u} X := by
    rw [hcol]
    exact congrArg (fun v ↦ E ≫ evalAtVertex v X) (postnikovIndexEdge_zero _)
  have hb : lift (SSet.const (iv 1)) (𝟙 _) ≫ s = E ≫ evalAtVertex (postnikovNatVertex.{u} 0) X := by
    rw [hcol]
    exact congrArg (fun v ↦ E ≫ evalAtVertex v X) (postnikovIndexEdge_one _)
  let L := lift (𝟙 _) (SSet.const (iv 0)) ≫ s
  let R := lift (𝟙 _) (SSet.const (iv 1)) ≫ s
  let T := lift (SSet.const (iv 0)) (𝟙 _) ≫ s
  let B := lift (SSet.const (iv 1)) (𝟙 _) ≫ s
  let xa : Edge (edgeVertex L 0) (edgeVertex L 1) := sqEdge (f := L) rfl rfl
  let xb : Edge (edgeVertex L 0) (edgeVertex R 0) := sqEdge (f := T) rfl rfl
  let ac : Edge (edgeVertex L 1) (edgeVertex R 1) := sqEdge (f := B) rfl rfl
  let bc : Edge (edgeVertex R 0) (edgeVertex R 1) := sqEdge (f := R) rfl rfl
  have hsq : homMk xa ≫ homMk ac = homMk xb ≫ homMk bc :=
    homMk_comp_eq_of_square (yonedaEquiv_symm_sqEdge _ _) (yonedaEquiv_symm_sqEdge _ _)
      (yonedaEquiv_symm_sqEdge _ _) (yonedaEquiv_symm_sqEdge _ _)
  have hid (v : X _⦋0⦌) : SSet.yonedaEquiv.symm (Edge.id v).edge = SSet.const (X := Δ[1]) v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  -- The left side is an identity.
  have hxa : IsIso (homMk xa) := by
    have h00 : edgeVertex L 0 = F.app (op ⦋0⦌) postnikovTopVertex.{u} :=
      (congrArg (fun f ↦ edgeVertex f 0) hl).trans (by
        rw [edgeVertex, ← Equiv.apply_symm_apply SSet.yonedaEquiv (iv 0), ← SSet.yonedaEquiv_comp,
          SSet.comp_const, SSet.yonedaEquiv_const])
    refine isIso_homMk_of_edge_eq (Edge.id (edgeVertex L 0)) xa ?_
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
    apply SSet.yonedaEquiv.symm.injective
    rw [show SSet.yonedaEquiv.symm xa.edge = L from yonedaEquiv_symm_sqEdge _ _, hid, h00]
    exact hl.symm
  -- The top side is an equivalence: the cone points at `∞` are both limits of identities.
  have hxb : IsIso (homMk xb) := by
    have hsrc : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ κ ≫
        evalAtVertex postnikovTopVertex.{u} X = SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) := by
      rw [← Category.assoc, hκ₁, Category.assoc,
        show postnikovTopVertex.{u} = postnikovIndexVertexOf ⊤ from rfl,
        towerTopEdge_comp_evalAtVertex, postnikovIndexEdge_top_top, SSet.const_comp,
        SSet.comp_const]
      rfl
    have hκtop : IsConstantConeMorphism (F.app (op ⦋0⦌) postnikovTopVertex.{u})
        (c ≫ evalAtVertex postnikovTopVertex.{u} X) (κ ≫ evalAtVertex postnikovTopVertex.{u} X) :=
      ⟨hsrc, by
        have h := congrArg (· ≫ evalAtVertex postnikovTopVertex.{u} X) hκ₀
        exact h⟩
    have htriv : IsConstantConeMorphism (F.app (op ⦋0⦌) postnikovTopVertex.{u})
        (SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) :
          simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X)
        (SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u})) :=
      ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩
    have hh := hκtop.areHomotopic_apexEdge htriv (hpt _)
      (isLimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_horn22 _)
    rw [hκtop.yonedaEquiv_symm_apexEdge_edge, htriv.yonedaEquiv_symm_apexEdge_edge,
      SSet.comp_const] at hh
    let i₀ := edgeOfMap (𝟙 (Δ[1] : SSet.{u}))
    have hmap (g : (Δ[1] : SSet.{u}) ⟶ X) : (i₀.map g).edge = SSet.yonedaEquiv g := by
      change g.app _ (SSet.yonedaEquiv (𝟙 _)) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    have hconst : IsIso (homMk (i₀.map (SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u})))) :=
      isIso_homMk_of_edge_eq (Edge.id (F.app (op ⦋0⦌) postnikovTopVertex.{u})) _
        (by rw [hmap, ← hid, Equiv.apply_symm_apply])
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hg : IsIso (homMk (i₀.map (simplicialJoinInl _ _ ≫ κ ≫
        evalAtVertex postnikovTopVertex.{u} X))) := by
      obtain ⟨θ⟩ := AreHomotopic.nonempty_mapHomotopyCategory_iso hh
      exact (NatIso.isIso_map_iff θ (homMk i₀)).2 hconst
    refine isIso_homMk_of_edge_eq _ xb ?_ hg
    rw [hmap]
    change _ = SSet.yonedaEquiv T
    rw [show T = E ≫ evalAtVertex postnikovTopVertex.{u} X from ht]
    rfl
  have hh := areHomotopic_of_commSq (f := ac) (g := bc)
    ((asIso (homMk xa)).symm ≪≫ asIso (homMk xb)) (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
        Category.assoc, ← hsq, IsIso.inv_hom_id_assoc])
  rw [show SSet.yonedaEquiv.symm ac.edge = B from yonedaEquiv_symm_sqEdge _ _,
    show SSet.yonedaEquiv.symm bc.edge = R from yonedaEquiv_symm_sqEdge _ _,
    show B = E ≫ evalAtVertex (postnikovNatVertex.{u} 0) X from hb,
    show R = SSet.yonedaEquiv.symm (towerLeg G 0).edge from hr] at hh
  exact hh

/-- **The base leg of the diagonal tower.** Let `F` be a limit tower in a quasicategory with
pullbacks. There is a limit tower `G` (the diagonal tower `G(a) = F(∞) ×_{F(a)} F(∞)`) and a morphism
of cones `κ` from the constant cone at `F(∞)` (with legs `F(∞) ⟶ F(0)`) to a pullback cone over
`F(∞) ⟶ F(0) ⟵ F(∞)`, such that the edge between the cone points, the diagonal
`F(∞) ⟶ F(∞) ×_{F(0)} F(∞)`, is equivalent to the leg `G(∞) ⟶ G(0)`. -/
theorem IsLimitTower.exists_diagonalTower_leg [X.Quasicategory]
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    {F : postnikovIndex.{u} ⟶ X} (hF : IsLimitTower F) :
    ∃ (G : postnikovIndex.{u} ⟶ X)
      (κ : simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X),
      IsLimitTower G ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
        diagonalConeCollapse.{u} ≫ postnikovTopToNatEdge.{u} 0 ≫ F ∧
      IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ) ∧
      simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
        Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ postnikovTopToNatEdge.{u} 0 ≫ F ∧
      AreHomotopic (simplicialJoinInl _ _ ≫ κ) (SSet.yonedaEquiv.symm (towerLeg G 0).edge) := by
  obtain ⟨c, hc, hlim, hpt⟩ := exists_pointwiseLimitDiagram (diagonalTowerCospan F)
    (fun a ↦ hpb _)
  obtain ⟨κ, h⟩ := hF.exists_diagonalTower_leg_of_cone hc hlim hpt
  exact ⟨_, κ, h⟩

end

end HigherToposTheory
