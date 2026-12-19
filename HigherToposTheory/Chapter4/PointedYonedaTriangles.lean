module

public import HigherToposTheory.Chapter4.PointedYonedaTransport
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Detecting transport by families of triangles

In the fixed-source arrow left fibration, a family of triangles represents
transport along its second edge. Its long edge is the transported family.
Transport respects homotopies in the strict source fibre. This gives a
triangle criterion for the pointed Yoneda comparison used with
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private theorem map_homotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h) H

private def triangleSweepOrder : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.1 = 0 then 0 else p.2.succ
  monotone' p q h := by
    have hp := h.1
    have hq := h.2
    dsimp only
    split_ifs <;> simp_all

private def triangleSweep : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun t ↦ SSet.stdSimplex.objMk (triangleSweepOrder.comp
    ((SSet.stdSimplex.asOrderHom t.1).prod (SSet.stdSimplex.asOrderHom t.2)))
  naturality _ _ _ := rfl

private def triangleSweepFamily (B : SSet.{u}) :
    Δ[1] ⊗ (B ⊗ Δ[1]) ⟶ B ⊗ (Δ[2] : SSet.{u}) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ triangleSweep)

private theorem triangleSweepFamily_source (B : SSet.{u}) :
    leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ triangleSweepFamily B =
      lift (fst B (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    apply SSet.stdSimplex.ext
    intro i
    rfl

private theorem triangleSweepFamily_target (B : SSet.{u}) :
    leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ triangleSweepFamily B =
      B ◁ (SSet.stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    apply SSet.stdSimplex.ext
    intro i
    rfl

private theorem triangleSweepFamily_start (B : SSet.{u}) :
    Δ[1] ◁ SSet.ι₀ ≫ triangleSweepFamily B =
      (β_ (Δ[1] : SSet.{u}) B).hom ≫ B ◁ (SSet.stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    apply SSet.stdSimplex.ext
    intro i
    change triangleSweepOrder (t.1 i, 0) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom (t.1 i)
    have h (j : Fin 2) : triangleSweepOrder (j, 0) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom j := by
      fin_cases j <;> rfl
    exact h (t.1 i)

private theorem triangleSweepFamily_end (B : SSet.{u}) :
    Δ[1] ◁ SSet.ι₁ ≫ triangleSweepFamily B =
      (β_ (Δ[1] : SSet.{u}) B).hom ≫ B ◁ (SSet.stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro t
    apply SSet.stdSimplex.ext
    intro i
    change triangleSweepOrder (t.1 i, 1) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom (t.1 i)
    have h (j : Fin 2) : triangleSweepOrder (j, 1) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom j := by
      fin_cases j <;> rfl
    exact h (t.1 i)

private abbrev atPoint {S : SSet.{u}} (x : S _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ S :=
  SSet.const x

private def endpointOfLift {B E S : SSet.{u}} {p : E ⟶ S} {g : B ⊗ Δ[1] ⟶ S}
    (l : B ⊗ Δ[1] ⟶ E) (hl : l ≫ p = g) (i : B ⟶ B ⊗ Δ[1]) :
    B ⟶ pullback (i ≫ g) p :=
  pullback.lift (𝟙 B) (i ≫ l) (by rw [Category.id_comp, Category.assoc, hl])

private theorem endpointOfLift_homotopy {B E S Q : SSet.{u}} [Q.KanComplex]
    {p : E ⟶ S} (hp : leftFibrations p) {g : B ⊗ Δ[1] ⟶ S}
    {l m : B ⊗ Δ[1] ⟶ E} (hl : l ≫ p = g) (hm : m ≫ p = g)
    (H : SSet.Homotopy (SSet.ι₀ ≫ l) (SSet.ι₀ ≫ m))
    (hH : H.h ≫ p = fst B Δ[1] ≫ SSet.ι₀ ≫ g)
    (q : pullback (SSet.ι₁ ≫ g) p ⟶ Q) :
    Nonempty (SSet.Homotopy (endpointOfLift l hl SSet.ι₁ ≫ q)
      (endpointOfLift m hm SSet.ι₁ ≫ q)) := by
  let T := pullback g p
  let l' : B ⊗ Δ[1] ⟶ T := pullback.lift (𝟙 _) l (by rw [Category.id_comp, hl])
  let m' : B ⊗ Δ[1] ⟶ T := pullback.lift (𝟙 _) m (by rw [Category.id_comp, hm])
  let H' : B ⊗ Δ[1] ⟶ T := pullback.lift (fst B Δ[1] ≫ SSet.ι₀) H.h
    (by rw [Category.assoc, hH])
  have h₀ : SSet.ι₀ ≫ H' = SSet.ι₀ ≫ l' := by
    apply pullback.hom_ext
    · simp [H', l', Category.assoc]
    · simpa only [H', l', Category.assoc, pullback.lift_snd] using H.h₀
  have h₁ : SSet.ι₁ ≫ H' = SSet.ι₀ ≫ m' := by
    apply pullback.hom_ext
    · simp [H', m', Category.assoc]
    · simpa only [H', m', Category.assoc, pullback.lift_snd] using H.h₁
  let k : Over.mk (SSet.ι₁ ≫ g) ⟶ Over.mk g := Over.homMk SSet.ι₁ rfl
  let j := ((Over.pullback p).map k).left
  have hj : rightAnodyneExtensions j :=
    smoothMaps_of_leftFibrations hp k (rightAnodyneExtensions_terminalCylinderEndpoint B)
  have hj' : IsIso (toKanHomotopyCategory.map j) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (rightAnodyneExtensions_le_anodyneExtensions _ hj)
  have hl' : endpointOfLift l hl SSet.ι₁ ≫ j = SSet.ι₁ ≫ l' := by
    apply pullback.hom_ext
    · simp [endpointOfLift, j, k, l', Category.assoc, Over.pullback_map_left]
    · simp [endpointOfLift, j, l', Category.assoc, Over.pullback_map_left]
  have hm' : endpointOfLift m hm SSet.ι₁ ≫ j = SSet.ι₁ ≫ m' := by
    apply pullback.hom_ext
    · simp [endpointOfLift, j, k, m', Category.assoc, Over.pullback_map_left]
    · simp [endpointOfLift, j, m', Category.assoc, Over.pullback_map_left]
  have h : toKanHomotopyCategory.map (SSet.ι₁ ≫ l') =
      toKanHomotopyCategory.map (SSet.ι₁ ≫ m') :=
    (map_homotopy (simplicialHomotopyOfCylinder l' rfl rfl)).symm.trans
      ((map_homotopy (simplicialHomotopyOfCylinder H' h₀ h₁)).trans
        (map_homotopy (simplicialHomotopyOfCylinder m' rfl rfl)))
  rw [← hl', ← hm', CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, cancel_mono] at h
  apply (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h]

/-- A cylinder family with its simplicial parameter first. -/
@[expose] def cylinderFamilyPrism {B S : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ cylinderMappingFiber x y) : B ⊗ Δ[1] ⟶ S :=
  (β_ B (Δ[1] : SSet.{u})).hom ≫ (cylinderMappingFiberHomEquiv x y b).val

/-- The initial endpoint is the chosen source vertex. -/
theorem cylinderFamilyPrism_zero {B S : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ cylinderMappingFiber x y) : SSet.ι₀ ≫ cylinderFamilyPrism b = SSet.const x := by
  rw [cylinderFamilyPrism, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  exact (cylinderMappingFiberHomEquiv x y b).property.1

/-- The terminal endpoint is the chosen target vertex. -/
theorem cylinderFamilyPrism_one {B S : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ cylinderMappingFiber x y) : SSet.ι₁ ≫ cylinderFamilyPrism b = SSet.const y := by
  rw [cylinderFamilyPrism, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  exact (cylinderMappingFiberHomEquiv x y b).property.2

private theorem standardSimplex_hom_ext_vertices {B : SSet.{u}} {m : ℕ}
    {f g : B ⟶ Δ[m]} (h : ∀ a : B _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.stdSimplex.ext
  intro i
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  have h' := (NatTrans.naturality_apply f v a).symm.trans
    ((h (B.map v a)).trans (NatTrans.naturality_apply g v a))
  exact congrArg (fun z : (Δ[m] : SSet.{u}) _⦋0⦌ ↦ z 0) h'

private theorem cylinderToSuffixPointJoin_blocks (n : ℕ) :
    cylinderToSuffixPointJoin.{u} n =
      cylinderToJoinBlocks (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) := by
  let j := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 0).hom
  apply (cancel_mono j).1
  apply standardSimplex_hom_ext_vertices
  rintro ⟨t, a⟩
  have ht (k : Fin 2) (h : t 0 = k) :
      (leftCylinderEndpoint k (Δ[n] : SSet.{u})).app (op ⦋0⦌) a = (t, a) := by
    apply Prod.ext
    · apply SSet.stdSimplex.ext
      intro i
      have hi : i = 0 := by omega
      subst i
      exact h.symm
    · rfl
  have h (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases h (t 0) with h | h
  · rw [← ht 0 h]
    have h' := (cylinderToSuffixPointJoin_endpoints.{u} n).1.trans
      (by simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using
        (leftCylinderEndpoint_zero_cylinderToJoinBlocks (𝟙 ⦋n⦌)
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).symm)
    exact ConcreteCategory.congr_hom
      (congr_app (congrArg (· ≫ j) h') (op ⦋0⦌)) a
  · rw [← ht 1 h]
    have h' := (cylinderToSuffixPointJoin_endpoints.{u} n).2.trans
      (leftCylinderEndpoint_one_cylinderToJoinBlocks (𝟙 ⦋n⦌)
        (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).symm
    exact ConcreteCategory.congr_hom
      (congr_app (congrArg (· ≫ j) h') (op ⦋0⦌)) a

set_option backward.isDefEq.respectTransparency false in
/-- On a strict right mapping-space family the universal prism is the
cylinder comparison, with the parameter first. -/
theorem pointOvercategoryArrowPrism_rightMapping {B S : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ rightMappingSpace x y) :
    ((b ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)) (SSet.const x)) ▷ Δ[1]) ≫
        pointOvercategoryArrowPrism y =
      cylinderFamilyPrism (b ≫ rightMappingSpaceCylinderInclusion x y) := by
  rw [pointOvercategoryArrowPrism_probe, cylinderFamilyPrism]
  let W := (rightMappingSpaceHomEquiv B x y b).val
  rw [← simplicialOvercategoryFiberHomEquiv_val, ← rightMappingSpaceHomEquiv_val]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a, t⟩
  let k : (Δ[n] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm a
  let e := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  let z := (SSet.stdSimplex.isTerminalObj₀.from B).app (op ⦋n⦌) a
  let c := (cylinderMappingFiberHomEquiv x y (b ≫ rightMappingSpaceCylinderInclusion x y)).val
  have hk : k.app (op ⦋n⦌) e = a := SSet.yonedaEquiv_symm_app_id a
  have hz : SSet.yonedaEquiv.symm z = SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  change W.app _ ((fatJoinCylinderComparison B Δ[0]).app _ ((a, z), t)) = c.app _ (t, a)
  rw [fatJoinCylinderComparison_app, hz]
  have h := cylinderToJoinBlocks_postcomp (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  rw [Category.comp_id, Category.id_comp] at h
  have hW :
      cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (k ×ₘ SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) =
        cylinderToSuffixPointJoin n ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (k ×ₘ 𝟙 Δ[0]) := by
    rw [cylinderToSuffixPointJoin_blocks, ← h, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [hW]

  have hc : Δ[1] ◁ k ≫ c =
      (cylinderToSuffixPointJoin n ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0])) ≫ W := by
    rw [← cylinderMappingFiberHomEquiv_naturality, ← Category.assoc k,
      rightMappingSpaceCylinderInclusion_computation, rightMappingSpaceHomEquiv_naturality,
      Category.assoc]
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋n⦌))
    ((t, e) : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌)
  change c.app _ (t, k.app _ e) = W.app _
    ((cylinderToSuffixPointJoin n ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0])).app _ (t, e)) at ha
  exact ha.symm.trans (congrArg (fun a' ↦ c.app _ (t, a')) hk)

/-- A triangle for each parameter simplex, with its three cylinder
families as the consecutive edges and the long edge. -/
structure CylinderFamilyTriangle {B S : SSet.{u}} {w x y : S _⦋0⦌}
    (first : B ⟶ cylinderMappingFiber w x) (second : B ⟶ cylinderMappingFiber x y)
    (long : B ⟶ cylinderMappingFiber w y) where
  triangle : B ⊗ Δ[2] ⟶ S
  edge₀₁ : B ◁ (SSet.stdSimplex.δ (2 : Fin 3)) ≫ triangle = cylinderFamilyPrism first
  edge₁₂ : B ◁ (SSet.stdSimplex.δ (0 : Fin 3)) ≫ triangle = cylinderFamilyPrism second
  edge₀₂ : B ◁ (SSet.stdSimplex.δ (1 : Fin 3)) ≫ triangle = cylinderFamilyPrism long

/-- A cylinder with fixed endpoints is a fixed-source arrow, forgetting
the equation at the target. -/
def cylinderToFixedSource {S : SSet.{u}} (x y : S _⦋0⦌) :
    cylinderMappingFiber x y ⟶ fixedSourceArrows x :=
  (fixedSourceTargetFiberIso x y).inv ≫ pullback.fst (fixedSourceArrowsTarget x) (atPoint y)

private theorem cylinderToFixedSource_target {S : SSet.{u}} (x y : S _⦋0⦌) :
    cylinderToFixedSource x y ≫ fixedSourceArrowsTarget x = SSet.const y := by
  rw [cylinderToFixedSource, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

private theorem cylinderToFixedSource_probe {B S : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ cylinderMappingFiber x y) :
    (fixedSourceArrowsHomEquiv x (b ≫ cylinderToFixedSource x y)).val =
      (cylinderMappingFiberHomEquiv x y b).val := by
  have h := fixedSourceTargetFiberIso_computation x y (b ≫ (fixedSourceTargetFiberIso x y).inv)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simpa only [cylinderToFixedSource, Category.assoc] using h.symm

namespace CylinderFamilyTriangle

variable {B S : SSet.{u}} {w x y : S _⦋0⦌}
  {first : B ⟶ cylinderMappingFiber w x} {second : B ⟶ cylinderMappingFiber x y}
  {long : B ⟶ cylinderMappingFiber w y} (F : CylinderFamilyTriangle first second long)

private theorem vertex₀ :
    lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≫ F.triangle =
      SSet.const w := by
  have h : SSet.ι₀ ≫ (B ◁ SSet.stdSimplex.δ (2 : Fin 3)) =
      lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · rw [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, lift_snd, SSet.const_comp]
      rfl
  rw [← h, Category.assoc, F.edge₀₁, cylinderFamilyPrism_zero]

/-- The family of triangles gives an actual lift in the fixed-source
arrow fibration over its second edge. -/
def fixedSourceLift : B ⊗ Δ[1] ⟶ fixedSourceArrows w :=
  (fixedSourceArrowsHomEquiv w).symm ⟨triangleSweepFamily B ≫ F.triangle, by
    rw [← Category.assoc, triangleSweepFamily_source]
    have h : (lift (fst B Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) :
        B ⊗ Δ[1] ⟶ B ⊗ Δ[2]) =
        fst B Δ[1] ≫ lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3))) := by
      rw [comp_lift, Category.comp_id, SSet.comp_const]
    rw [h, Category.assoc, F.vertex₀, SSet.comp_const]⟩

private theorem fixedSourceLift_probe :
    (fixedSourceArrowsHomEquiv w F.fixedSourceLift).val = triangleSweepFamily B ≫ F.triangle := by
  rw [fixedSourceLift, Equiv.apply_symm_apply]

theorem fixedSourceLift_target :
    F.fixedSourceLift ≫ fixedSourceArrowsTarget w = cylinderFamilyPrism second := by
  rw [← fixedSourceArrowsHomEquiv_target, F.fixedSourceLift_probe, ← Category.assoc,
    triangleSweepFamily_target, F.edge₁₂]

theorem fixedSourceLift_zero :
    SSet.ι₀ ≫ F.fixedSourceLift = first ≫ cylinderToFixedSource w x := by
  apply (fixedSourceArrowsHomEquiv w).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality, F.fixedSourceLift_probe, ← Category.assoc,
    triangleSweepFamily_start, Category.assoc, F.edge₀₁, cylinderToFixedSource_probe,
    cylinderFamilyPrism, SymmetricCategory.symmetry_assoc]

theorem fixedSourceLift_one :
    SSet.ι₁ ≫ F.fixedSourceLift = long ≫ cylinderToFixedSource w y := by
  apply (fixedSourceArrowsHomEquiv w).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality, F.fixedSourceLift_probe, ← Category.assoc,
    triangleSweepFamily_end, Category.assoc, F.edge₀₂, cylinderToFixedSource_probe,
    cylinderFamilyPrism, SymmetricCategory.symmetry_assoc]

include F in
/-- The long edge agrees up to homotopy with the endpoint of every lift
over the second edge whose source is homotopic to the first edge,
through cylinders with the same two endpoints. -/
theorem homotopy_endpoint [S.Quasicategory]
    (l : B ⊗ Δ[1] ⟶ fixedSourceArrows w)
    (hβ : l ≫ fixedSourceArrowsTarget w = cylinderFamilyPrism second)
    (s : B ⟶ cylinderMappingFiber w x) (t : B ⟶ cylinderMappingFiber w y)
    (hs : SSet.ι₀ ≫ l = s ≫ cylinderToFixedSource w x)
    (ht : SSet.ι₁ ≫ l = t ≫ cylinderToFixedSource w y)
    (H : SSet.Homotopy s first) : Nonempty (SSet.Homotopy t long) := by
  let := cylinderMappingFiber_kanComplex w y
  let p := fixedSourceArrowsTarget w
  let g := cylinderFamilyPrism second
  let j : pullback (SSet.ι₁ ≫ g) p ⟶ pullback p (atPoint y) :=
    pullback.lift (pullback.snd (SSet.ι₁ ≫ g) p) (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        rw [SSet.comp_const, ← pullback.condition]
        exact (congrArg (pullback.fst (SSet.ι₁ ≫ g) p ≫ ·)
          (cylinderFamilyPrism_one second)).trans (SSet.comp_const _ _))
  let q := j ≫ (fixedSourceTargetFiberIso w y).hom
  have hH0 : SSet.ι₀ ≫ (H.h ≫ cylinderToFixedSource w x) = SSet.ι₀ ≫ l := by
    rw [← Category.assoc, H.h₀, hs]
  have hH1 : SSet.ι₁ ≫ (H.h ≫ cylinderToFixedSource w x) = SSet.ι₀ ≫ F.fixedSourceLift := by
    rw [← Category.assoc, H.h₁, F.fixedSourceLift_zero]
  let h : SSet.Homotopy (SSet.ι₀ ≫ l) (SSet.ι₀ ≫ F.fixedSourceLift) :=
    { h := H.h ≫ cylinderToFixedSource w x
      h₀ := hH0
      h₁ := hH1
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨e, _⟩
        exact e.property.elim }
  have hh : h.h ≫ p = fst B Δ[1] ≫ SSet.ι₀ ≫ g := by
    change (H.h ≫ cylinderToFixedSource w x) ≫ p = _
    rw [Category.assoc, cylinderToFixedSource_target, cylinderFamilyPrism_zero,
      SSet.comp_const, SSet.comp_const]
  have Ht := endpointOfLift_homotopy (leftFibrations_fixedSourceArrowsTarget w)
    hβ F.fixedSourceLift_target h hh q
  have endEq (m : B ⊗ Δ[1] ⟶ fixedSourceArrows w) (hm : m ≫ p = g)
      (v : B ⟶ cylinderMappingFiber w y)
      (hv : SSet.ι₁ ≫ m = v ≫ cylinderToFixedSource w y) :
      endpointOfLift m hm SSet.ι₁ ≫ q = v := by
    let e := fixedSourceTargetFiberIso w y
    apply (cancel_mono e.inv).1
    change (endpointOfLift m hm SSet.ι₁ ≫ j ≫ e.hom) ≫ e.inv = v ≫ e.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, show j ≫ pullback.fst p (atPoint y) = pullback.snd (SSet.ι₁ ≫ g) p
        from pullback.lift_fst _ _ _, endpointOfLift, pullback.lift_snd, hv,
        cylinderToFixedSource, Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [endEq l hβ t ht, endEq F.fixedSourceLift F.fixedSourceLift_target long
    F.fixedSourceLift_one] using Ht

end CylinderFamilyTriangle

private abbrev liftSSet := SSet.uliftFunctor.{u + 1, u}
private abbrev liftedKan (X : KanCat.{u}) := liftSSet.obj X.obj
private abbrev liftedHom (X Y : KanCat.{u}) := liftSSet.obj ((ihom X.obj).obj Y.obj)

/-- Evaluation before passing from the lifted target Kan complex to the pointed fibre. -/
@[expose] def liftedKanEvaluation (X Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.obj ⊗ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj Y.obj :=
  Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) X.obj ((ihom X.obj).obj Y.obj) ≫
    (SSet.uliftFunctor.{u + 1, u}).map ((ihom.ev X.obj).app Y.obj)

/-- The cylinder family of the lifted internal hom. -/
abbrev pointedRightCylinder (X Y : KanCat.{u}) :=
  spacesInternalHomToRightMapping X Y ≫
    rightMappingSpaceCylinderInclusion (spaces.ofKan X) (spaces.ofKan Y)

/-- The precise triangle needed to compare transport with enriched
evaluation. Its parameter consists of a point of `X` and a map from
`X` to `Y`. Its long edge is the evaluated point of `Y`. -/
abbrev PointedEvaluationTriangle (X Y : KanCat.{u}) :=
  let A := (SSet.uliftFunctor.{u + 1, u}).obj X.obj
  let T := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)
  CylinderFamilyTriangle (fst A T ≫ liftedSpaceToCylinder X)
    (snd A T ≫ pointedRightCylinder X Y) (liftedKanEvaluation X Y ≫ liftedSpaceToCylinder Y)

set_option backward.isDefEq.respectTransparency false in
/-- A family of coherent-nerve triangles with the prescribed first, second
and evaluation edges proves fibrewise equivalence of the actual pointed
Yoneda map. -/
theorem pointedMappingYonedaFiberMap_inverse_of_triangle (X Y : KanCat.{u})
    (F : PointedEvaluationTriangle X Y) :
    HasSimplicialHomotopyInverse (pointedMappingYonedaFiberMap X Y) := by
  let b := pointedMappingPrismFamily X Y
  let w := spaces.ofKan (onePointSpace.{u})
  let x := spaces.ofKan X
  let y := spaces.ofKan Y
  let a := pointedSpacesToFixedSourceArrows.{u}
  let : (pointedSpaceFiber y).KanComplex := pointedSpaceFiber_kan y
  let := cylinderMappingFiber_kanComplex w y
  obtain ⟨L⟩ := nonempty_pointOvercategoryPrismLift leftFibrations_pointedSpacesProjection b
  let l := L.arrow ≫ a
  have hβ : l ≫ fixedSourceArrowsTarget w = cylinderFamilyPrism (snd (liftedKan X) (liftedHom X Y) ≫ pointedRightCylinder X Y) := by
    dsimp only [l]
    rw [Category.assoc, pointedSpacesToFixedSourceArrows_target, L.over, pointedMappingPrismFamily_fst]
    let f := snd (liftedKan X) (liftedHom X Y) ≫ spacesInternalHomToRightMapping X Y
    change ((f ≫ pullback.fst (simplicialOvercategoryProjection (atPoint y)) (atPoint x)) ▷ Δ[1]) ≫
      pointOvercategoryArrowPrism y = _
    rw [pointOvercategoryArrowPrism_rightMapping f]
    simp only [f, Category.assoc, pointedRightCylinder]
  let s := fst (liftedKan X) (liftedHom X Y) ≫ liftedSpaceToPointedFiber X ≫ pointedFiberToCylinder X
  let t := L.endpoint ≫ pointedFiberToCylinder Y
  have hs : SSet.ι₀ ≫ l = s ≫ cylinderToFixedSource w x := by
    dsimp only [l]
    rw [← Category.assoc, L.source, Category.assoc, pointedMappingPrismFamily_snd_assoc]
    simp only [s, cylinderToFixedSource, Category.assoc]
    rw [pointedFiberToCylinder_fixedSource]
  have ht : SSet.ι₁ ≫ l = t ≫ cylinderToFixedSource w y := by
    dsimp only [l]
    rw [← Category.assoc]
    simp only [t, cylinderToFixedSource, Category.assoc]
    rw [pointedFiberToCylinder_fixedSource, L.endpoint_snd_assoc]
  obtain ⟨Hs⟩ := liftedSpaceToPointedFiber_cylinder X
  obtain ⟨Hs'⟩ := KanHomotopyCategory.homotopy_precomp (fst (liftedKan X) (liftedHom X Y)) Hs
  obtain ⟨Ht⟩ := F.homotopy_endpoint l hβ s t hs ht Hs'
  obtain ⟨Hy⟩ := liftedSpaceToPointedFiber_cylinder Y
  obtain ⟨Hy'⟩ := KanHomotopyCategory.homotopy_precomp (liftedKanEvaluation X Y) Hy
  have h : toKanHomotopyCategory.map t =
      toKanHomotopyCategory.map (uncurry (pointedMappingFiberPostcompose X Y) ≫ pointedFiberToCylinder Y) := by
    rw [pointedMappingFiberPostcompose_uncurry]
    simpa only [liftedKanEvaluation, Category.assoc] using
      (map_homotopy Ht).trans (map_homotopy Hy').symm
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (pointedFiberToCylinder_inverse Y)
  change toKanHomotopyCategory.map (L.endpoint ≫ pointedFiberToCylinder Y) = _ at h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, cancel_mono] at h
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 h
  exact pointedMappingYonedaFiberMap_inverse_of_transport X Y L H

end

end HigherToposTheory
