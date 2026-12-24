module

public import HigherToposTheory.Chapter3.MarkedStraighteningProductTargetChange
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
import all HigherToposTheory.Chapter3.MarkedStraighteningProductTargetChange
import all HigherToposTheory.Chapter3.MarkedStraighteningProductReduction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Edge-edge target-change reduction for marked straightening products

This file carries out the reduction of the four edge-edge cases of
**HTT Proposition 3.2.1.13** (April 9, 2017, printed pp. 176–177,
[PDF pp. 194–195](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194))
from arbitrary targets `(φ : C[Δ[1]] ⟶ B, φ' : C[Δ[1]] ⟶ B')` to the single
initial-vertex component `(v₀, v₀)` of the universal comparison over
`C[Δ[1]] × C[Δ[1]]`:

* Explicit computation and 1-pushout presentation of `St⁺_{id}(Δ[1]♭)` and
  `St⁺_{id}(Δ[1]♯)` over `I := C[Δ[1]]`, showing that
  `extendExteriorProductComparison φ φ'` is an isomorphism on all four pairs.
* Latching pushout decomposition of marked diagrams over `I × I`, reducing
  `extend (φ × φ')` to the `(v₀, v₀)` component whenever the other three
  components are isomorphisms and the target latching map is a cofibration.
* General cosieve invariance for `MarkedSSetOver S` (combining the boundary and
  edge-marking lemmas from `MarkedStraighteningProductTargetChange`), yielding
  isomorphism of the universal edge-edge comparison at `(v₁, v₁)`, `(v₀, v₁)`,
  and `(v₁, v₀)`.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Geometry of `I = C[Δ[1]]` and `I × I` -/

/-- The coherent realization of the standard 1-simplex `Δ[1]`. -/
abbrev intervalCat : SmallSimplicialCategory.{u} :=
  coherentRealization.obj (Δ[1] : SSet.{u})

/-- The identity functor on `I = C[Δ[1]]`. -/
abbrev idI : intervalCat.{u} ⟶ intervalCat.{u} := 𝟙 intervalCat.{u}

/-- The initial vertex `0` of `I = C[Δ[1]]`. -/
def intervalV₀ : intervalCat.{u} :=
  vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 0)

/-- The terminal vertex `1` of `I = C[Δ[1]]`. -/
def intervalV₁ : intervalCat.{u} :=
  vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 1)

/-- The minimally marked interval over `Δ[1]`. -/
abbrev intervalFlatOver : MarkedSSetOver (Δ[1] : SSet.{u}) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))

/-- The maximally marked interval over `Δ[1]`. -/
abbrev intervalSharpOver : MarkedSSetOver (Δ[1] : SSet.{u}) :=
  MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))

/-- The ordinal thickening isomorphism `I ≅ cosimplicialThickening.obj ⦋1⦌`. -/
abbrev intervalOrdinalIso : intervalCat.{u} ≅ cosimplicialThickening.{u}.obj ⦋1⦌ :=
  coherentRealizationStdSimplexIso.app ⦋1⦌

private theorem intervalOrdinalIso_hom_obj_vertex (k : Fin 2) :
    intervalOrdinalIso.{u}.hom.obj
      (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k)) =
      ⟨⟨k⟩⟩ := by
  have hI := coherentRealizationObjectsIso_stdSimplex.{u} ⦋1⦌
    (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k))
  have hInv : coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u})
      (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k)) =
      stdSimplex.obj₀Equiv.symm k :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app _) _
  rw [hInv] at hI
  have h0 := congrArg (fun t ↦ (stdSimplex.objEquiv t).toOrderHom 0) hI
  have hL : (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm k)).toOrderHom 0 = k := rfl
  rw [hL] at h0
  have h1 : (intervalOrdinalIso.{u}.hom.obj
      (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k))).as.down = k :=
    h0.symm
  rcases hz : intervalOrdinalIso.{u}.hom.obj
      (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k)) with ⟨⟨a⟩⟩
  rw [hz] at h1
  change a = k at h1
  exact congrArg (fun t : Fin 2 ↦ (⟨⟨t⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌)) h1

theorem intervalOrdinalIso_hom_v₀ :
    intervalOrdinalIso.{u}.hom.obj intervalV₀.{u} = ⟨⟨0⟩⟩ :=
  intervalOrdinalIso_hom_obj_vertex 0

theorem intervalOrdinalIso_hom_v₁ :
    intervalOrdinalIso.{u}.hom.obj intervalV₁.{u} = ⟨⟨1⟩⟩ :=
  intervalOrdinalIso_hom_obj_vertex 1

theorem intervalOrdinalIso_inv_zero :
    intervalOrdinalIso.{u}.inv.obj ⟨⟨0⟩⟩ = intervalV₀.{u} := by
  rw [← intervalOrdinalIso_hom_v₀]
  exact congrArg (fun F : intervalCat.{u} ⟶ intervalCat.{u} ↦ F.obj intervalV₀)
    intervalOrdinalIso.hom_inv_id

theorem intervalOrdinalIso_inv_one :
    intervalOrdinalIso.{u}.inv.obj ⟨⟨1⟩⟩ = intervalV₁.{u} := by
  rw [← intervalOrdinalIso_hom_v₁]
  exact congrArg (fun F : intervalCat.{u} ⟶ intervalCat.{u} ↦ F.obj intervalV₁)
    intervalOrdinalIso.hom_inv_id

theorem intervalCat_obj_cases (x : intervalCat.{u}) : x = intervalV₀ ∨ x = intervalV₁ := by
  have hx : x = intervalOrdinalIso.inv.obj (intervalOrdinalIso.hom.obj x) :=
    (congrArg (fun F : intervalCat.{u} ⟶ intervalCat.{u} ↦ F.obj x)
      intervalOrdinalIso.hom_inv_id).symm
  rcases h : intervalOrdinalIso.hom.obj x with ⟨⟨k⟩⟩
  fin_cases k
  · left
    exact hx.trans ((congrArg intervalOrdinalIso.inv.obj h).trans intervalOrdinalIso_inv_zero)
  · right
    exact hx.trans ((congrArg intervalOrdinalIso.inv.obj h).trans intervalOrdinalIso_inv_one)

private def intervalCat_obj_psum (x : intervalCat.{u}) :
    PSum (x = intervalV₀) (x = intervalV₁) :=
  match h : (intervalOrdinalIso.hom.obj x).as.down with
  | 0 => PSum.inl (by
      have hx := (congrArg (fun F : intervalCat.{u} ⟶ intervalCat.{u} ↦ F.obj x)
        intervalOrdinalIso.hom_inv_id).symm
      have h' : intervalOrdinalIso.hom.obj x = ⟨⟨0⟩⟩ := by
        rcases hh : intervalOrdinalIso.hom.obj x with ⟨⟨k⟩⟩
        rw [hh] at h
        change k = 0 at h
        subst h
        rfl
      exact hx.trans ((congrArg intervalOrdinalIso.inv.obj h').trans intervalOrdinalIso_inv_zero))
  | 1 => PSum.inr (by
      have hx := (congrArg (fun F : intervalCat.{u} ⟶ intervalCat.{u} ↦ F.obj x)
        intervalOrdinalIso.hom_inv_id).symm
      have h' : intervalOrdinalIso.hom.obj x = ⟨⟨1⟩⟩ := by
        rcases hh : intervalOrdinalIso.hom.obj x with ⟨⟨k⟩⟩
        rw [hh] at h
        change k = 1 at h
        subst h
        rfl
      exact hx.trans ((congrArg intervalOrdinalIso.inv.obj h').trans intervalOrdinalIso_inv_one))

theorem intervalV₀_ne_intervalV₁ : intervalV₀.{u} ≠ intervalV₁.{u} := by
  intro h
  have h' := congrArg intervalOrdinalIso.hom.obj h
  rw [intervalOrdinalIso_hom_v₀, intervalOrdinalIso_hom_v₁] at h'
  have : (0 : Fin 2) = 1 :=
    congrArg (fun z : cosimplicialThickening.{u}.obj ⦋1⦌ ↦ z.as.down) h'
  exact absurd this (by decide)

/-- A simplicial set isomorphic to `nerve C` for a category with a unique object and unique
morphisms is terminal. -/
private def isTerminal_nerve_of_unique {C : Type u} [SmallCategory C]
    [Unique C] [Quiver.IsThin C] : IsTerminal (nerve C) :=
  IsTerminal.ofUniqueHom
    (fun X ↦
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦
          { obj := fun _ ↦ default
            map := fun _ ↦ 𝟙 default
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro _
          apply nerve.ext_of_isThin
          funext _
          exact Subsingleton.elim _ _ })
    (fun X m ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      apply nerve.ext_of_isThin
      funext i
      exact Subsingleton.elim _ _)

/-- A simplicial set whose nerve comes from an empty category is initial. -/
private def isInitial_nerve_of_isEmpty {C : Type u} [SmallCategory C] [IsEmpty C] :
    IsInitial (nerve C) :=
  IsInitial.ofUniqueHom
    (fun X ↦
      { app := fun _ ↦ TypeCat.ofHom fun a ↦ (IsEmpty.false (a.obj 0)).elim
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro a
          exact (IsEmpty.false (a.obj 0)).elim })
    (fun X m ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro a
      exact (IsEmpty.false (a.obj 0)).elim)

/-- A simplicial thickening path category between adjacent or equal elements of a linear order
has a unique object. -/
private abbrev uniquePathOfAdjacent {J : Type u} [LinearOrder J] {x y : J}
    (hxy : x ≤ y) (hadj : ∀ z : J, x ≤ z → z ≤ y → z = x ∨ z = y) :
    Unique ((SimplicialThickening.mk x : SimplicialThickening J) ⟶ SimplicialThickening.mk y) where
  default := thickeningEndpointPath x y hxy
  uniq p := by
    apply SimplicialThickening.Path.ext
    ext z
    constructor
    · intro hz
      rcases hadj z (p.left_le z hz) (p.le_right z hz) with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · intro hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact p.left
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact p.right

/-- Hom simplicial set iso induced by an isomorphism of small simplicial categories. -/
private def homIsoOfSCatIso {C D : SmallSimplicialCategory.{u}} (e : C ≅ D) (x y : C) :
    (x ⟶[SSet.{u}] y) ≅ (e.hom.obj x ⟶[SSet.{u}] e.hom.obj y) where
  hom := e.hom.map x y
  inv := homMap e.inv
    (congrArg (fun F : C ⟶ C ↦ F.obj x) e.hom_inv_id)
    (congrArg (fun F : C ⟶ C ↦ F.obj y) e.hom_inv_id)
  hom_inv_id := by
    have h := homMap_comp (F := e.hom) (G := e.inv) (H := 𝟙 C) e.hom_inv_id
      rfl rfl
      (congrArg (fun F : C ⟶ C ↦ F.obj x) e.hom_inv_id)
      (congrArg (fun F : C ⟶ C ↦ F.obj y) e.hom_inv_id) rfl rfl
    change (e.hom.map x y ≫ 𝟙 _) ≫ _ = _ at h
    rw [Category.comp_id] at h
    exact h.trans (by simp [homMap]; rfl)
  inv_hom_id := by
    have hx := congrArg (fun F : C ⟶ C ↦ F.obj x) e.hom_inv_id
    have hy := congrArg (fun F : C ⟶ C ↦ F.obj y) e.hom_inv_id
    have h := homMap_comp (F := e.inv) (G := e.hom) (H := 𝟙 D) e.inv_hom_id
      hx hy rfl rfl rfl rfl
    change _ ≫ (e.hom.map x y ≫ 𝟙 _) = _ at h
    rw [Category.comp_id] at h
    exact h.trans (by simp [homMap]; rfl)

/-- Every forward or endomorphism Hom in `I = C[Δ[1]]` is terminal. -/
def isTerminal_intervalCat_hom (x y : intervalCat.{u})
    (h : x = intervalV₀ ∨ y = intervalV₁) : IsTerminal (x ⟶[SSet.{u}] y) := by
  let e : (x ⟶[SSet.{u}] y) ≅ (intervalOrdinalIso.hom.obj x ⟶[SSet.{u}] intervalOrdinalIso.hom.obj y) :=
    homIsoOfSCatIso intervalOrdinalIso x y
  have hT : IsTerminal (intervalOrdinalIso.hom.obj x ⟶[SSet.{u}] intervalOrdinalIso.hom.obj y) := by
    rcases intervalCat_obj_psum x with rfl | rfl <;> rcases intervalCat_obj_psum y with rfl | rfl
    · rw [intervalOrdinalIso_hom_v₀]
      letI : Quiver.IsThin ((⟨⟨(0 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(0 : Fin 2)⟩⟩) :=
        inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
      letI : Unique ((⟨⟨(0 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(0 : Fin 2)⟩⟩) :=
        uniquePathOfAdjacent le_rfl fun z h1 h2 ↦ Or.inl (le_antisymm h2 h1)
      exact isTerminal_nerve_of_unique
    · rw [intervalOrdinalIso_hom_v₀, intervalOrdinalIso_hom_v₁]
      letI : Quiver.IsThin ((⟨⟨(0 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(1 : Fin 2)⟩⟩) :=
        inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
      letI : Unique ((⟨⟨(0 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(1 : Fin 2)⟩⟩) :=
        uniquePathOfAdjacent (by decide : (⟨(0 : Fin 2)⟩ : ULift.{u} (Fin 2)) ≤ ⟨(1 : Fin 2)⟩)
          fun ⟨z⟩ _ _ ↦ by
            fin_cases z
            · exact Or.inl rfl
            · exact Or.inr rfl
      exact isTerminal_nerve_of_unique
    · exfalso
      rcases h with h0 | h1
      · exact intervalV₀_ne_intervalV₁ h0.symm
      · exact intervalV₀_ne_intervalV₁ h1
    · rw [intervalOrdinalIso_hom_v₁]
      letI : Quiver.IsThin ((⟨⟨(1 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(1 : Fin 2)⟩⟩) :=
        inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
      letI : Unique ((⟨⟨(1 : Fin 2)⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨(1 : Fin 2)⟩⟩) :=
        uniquePathOfAdjacent le_rfl fun z h1 h2 ↦ Or.inl (le_antisymm h2 h1)
      exact isTerminal_nerve_of_unique
  exact IsTerminal.ofIso hT e.symm

/-- The backward Hom `v₁ ⟶ v₀` in `I = C[Δ[1]]` is initial. -/
def isInitial_intervalCat_hom_v₁_v₀ : IsInitial (intervalV₁.{u} ⟶[SSet.{u}] intervalV₀.{u}) := by
  let e : (intervalV₁.{u} ⟶[SSet.{u}] intervalV₀.{u}) ≅
      (intervalOrdinalIso.hom.obj intervalV₁ ⟶[SSet.{u}] intervalOrdinalIso.hom.obj intervalV₀) :=
    homIsoOfSCatIso intervalOrdinalIso intervalV₁ intervalV₀
  have hI : IsInitial
      (intervalOrdinalIso.hom.obj intervalV₁ ⟶[SSet.{u}] intervalOrdinalIso.hom.obj intervalV₀) := by
    rw [intervalOrdinalIso_hom_v₁, intervalOrdinalIso_hom_v₀]
    letI : IsEmpty ((⟨⟨1⟩⟩ : cosimplicialThickening.{u}.obj ⦋1⦌) ⟶ ⟨⟨0⟩⟩) :=
      ⟨fun p ↦ by
        have hle := p.left_le _ p.right
        exact absurd hle (by decide)⟩
    exact isInitial_nerve_of_isEmpty
  exact IsInitial.ofIso hI e.symm

/-- Product of an initial simplicial set with any simplicial set is initial. -/
private def isInitial_tensor_left {A B : SSet.{u}} (hA : IsInitial A) : IsInitial (A ⊗ B) :=
  IsInitial.ofUniqueHom
    (fun X ↦ fst A B ≫ hA.to X)
    (fun X m ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, _⟩
      exact ((hA.to (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app d a).property.elim)

/-- Product of any simplicial set with an initial simplicial set is initial. -/
private def isInitial_tensor_right {A B : SSet.{u}} (hB : IsInitial B) : IsInitial (A ⊗ B) :=
  IsInitial.ofUniqueHom
    (fun X ↦ snd A B ≫ hB.to X)
    (fun X m ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨_, b⟩
      exact ((hB.to (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app d b).property.elim)

/-- Product of two terminal simplicial sets is terminal. -/
private def isTerminal_tensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ lift (hA.from X) (hB.from X))
    (fun X m ↦ by apply CartesianMonoidalCategory.hom_ext; exact hA.hom_ext _ _; exact hB.hom_ext _ _)

/-- The product simplicial category `I × I`. -/
abbrev II : SmallSimplicialCategory.{u} :=
  SimplicialCategoryProduct.obj intervalCat.{u} intervalCat.{u}

abbrev p00 : II.{u} := (intervalV₀, intervalV₀)
abbrev p01 : II.{u} := (intervalV₀, intervalV₁)
abbrev p10 : II.{u} := (intervalV₁, intervalV₀)
abbrev p11 : II.{u} := (intervalV₁, intervalV₁)

/-- Forward/endomorphism Homs in `I × I` are terminal. -/
def isTerminal_IProdI_hom (x y : II.{u})
    (h1 : x.1 = intervalV₀ ∨ y.1 = intervalV₁)
    (h2 : x.2 = intervalV₀ ∨ y.2 = intervalV₁) :
    IsTerminal (x ⟶[SSet.{u}] y) :=
  isTerminal_tensor (isTerminal_intervalCat_hom x.1 y.1 h1) (isTerminal_intervalCat_hom x.2 y.2 h2)

/-- Backward Homs in the first coordinate of `I × I` are initial. -/
def isInitial_IProdI_hom_fst {x y : II.{u}} (hx : x.1 = intervalV₁) (hy : y.1 = intervalV₀) :
    IsInitial (x ⟶[SSet.{u}] y) := by
  have h : (x.1 ⟶[SSet.{u}] y.1) = (intervalV₁.{u} ⟶[SSet.{u}] intervalV₀.{u}) := by
    rw [hx, hy]
  exact isInitial_tensor_left (IsInitial.ofIso isInitial_intervalCat_hom_v₁_v₀ (eqToIso h.symm))

/-- Backward Homs in the second coordinate of `I × I` are initial. -/
def isInitial_IProdI_hom_snd {x y : II.{u}} (hx : x.2 = intervalV₁) (hy : y.2 = intervalV₀) :
    IsInitial (x ⟶[SSet.{u}] y) := by
  have h : (x.2 ⟶[SSet.{u}] y.2) = (intervalV₁.{u} ⟶[SSet.{u}] intervalV₀.{u}) := by
    rw [hx, hy]
  exact isInitial_tensor_right (IsInitial.ofIso isInitial_intervalCat_hom_v₁_v₀ (eqToIso h.symm))

/-! ### Section 2: Explicit computation and 1-pushout presentation of `St⁺_{idI}(E♭)` and `St⁺_{idI}(E♯)` -/

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- `Path ⟨0⟩ ⟨2⟩` in `ULift (Fin 3)` is isomorphic as a simplicial set to `Δ[1]` via
`thickeningTriangleEdge`. -/
private def path02NerveIso :
    (Δ[1] : SSet.{u}) ≅
      (triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) where
  hom := thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
    (z := triangleOrdinalVertex 2) (by decide) (by decide)
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (σ.obj i).I then 1 else 0, by
            intro i j hij
            have hsub : (σ.obj i).I ⊆ (σ.obj j).I := leOfHom (σ.map (homOfLE hij)).hom
            by_cases h1 : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (σ.obj i).I
            · simp [h1, hsub h1]
            · simp [h1]⟩)
      naturality := fun d₁ d₂ f ↦ by
        apply ConcreteCategory.hom_ext
        intro σ
        apply stdSimplex.objEquiv.injective
        ext i
        rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext i
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
      ConcreteCategory.id_apply, TypeCat.hom_ofHom]
    change ((stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i : ℕ) = _
    rw [Equiv.apply_symm_apply]
    change Fin.val (if (⟨1⟩ : ULift.{u} (Fin 3)) ∈
        (((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
          (z := triangleOrdinalVertex 2) (by decide) (by decide)).app d a).obj i).I
        then (1 : Fin 2) else 0) = ((stdSimplex.objEquiv a).toOrderHom i : ℕ)
    have hnat : ((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
          (z := triangleOrdinalVertex 2) (by decide) (by decide)).app d a).obj i =
        ((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
          (z := triangleOrdinalVertex 2) (by decide) (by decide)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv a).toOrderHom i))).obj 0 := by
      have hn := ConcreteCategory.congr_hom
        ((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
          (z := triangleOrdinalVertex 2) (by decide) (by decide)).naturality
            (⦋0⦌.const (unop d) i).op) a
      simp only [ConcreteCategory.comp_apply] at hn
      have ha' : (Δ[1] : SSet.{u}).map (⦋0⦌.const (unop d) i).op a =
          stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv a).toOrderHom i) := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
      rw [ha'] at hn
      exact (congrArg (fun x ↦ x.obj 0) hn).symm
    rw [hnat]
    rcases hk : (stdSimplex.objEquiv a).toOrderHom i with ⟨k, hklt⟩
    match k, hklt with
    | 0, _ =>
      have hsrc := congrArg (fun x ↦ x.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (thickeningTriangleEdge_source (x := triangleOrdinalVertex.{u} 0)
            (y := triangleOrdinalVertex.{u} 1) (z := triangleOrdinalVertex.{u} 2)
            (by decide) (by decide)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))
      have hd1 : (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hd1] at hsrc
      change Fin.val (if (⟨1⟩ : ULift.{u} (Fin 3)) ∈
          (((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
            (z := triangleOrdinalVertex 2) (by decide) (by decide)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)).obj 0).I then (1 : Fin 2) else 0) = 0
      rw [hsrc]
      simp [thickeningVertexOfPath, thickeningEndpointPath]
    | 1, _ =>
      have htgt := congrArg (fun x ↦ x.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (thickeningTriangleEdge_target (x := triangleOrdinalVertex.{u} 0)
            (y := triangleOrdinalVertex.{u} 1) (z := triangleOrdinalVertex.{u} 2)
            (by decide) (by decide)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0))
      have hd0 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hd0] at htgt
      change Fin.val (if (⟨1⟩ : ULift.{u} (Fin 3)) ∈
          (((thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
            (z := triangleOrdinalVertex 2) (by decide) (by decide)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1)).obj 0).I then (1 : Fin 2) else 0) = 1
      rw [htgt]
      simp [thickeningVertexOfPath, thickeningEndpointPath, SimplicialThickening.comp_I]
  inv_hom_id := by
    let direct : triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2 :=
      thickeningEndpointPath (triangleOrdinalVertex.{u} 0).as (triangleOrdinalVertex.{u} 2).as (by decide)
    let first : triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 1 :=
      thickeningEndpointPath (triangleOrdinalVertex.{u} 0).as (triangleOrdinalVertex.{u} 1).as (by decide)
    let second : triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2 :=
      thickeningEndpointPath (triangleOrdinalVertex.{u} 1).as (triangleOrdinalVertex.{u} 2).as (by decide)
    let inc : direct ⟶ (first ≫ second) :=
      InducedCategory.homMk (homOfLE (show direct.I ⊆ (first ≫ second).I from by
        intro t ht
        change t ∈ first.I ∪ second.I
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · exact Or.inl first.left
        · rw [Set.mem_singleton_iff] at ht
          subst t
          exact Or.inr second.right))
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro σ
    have : Quiver.IsThin (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2) :=
      inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
    apply nerve.ext_of_isThin
    funext i
    apply SimplicialThickening.Path.ext
    ext z
    rcases z with ⟨z⟩
    change (⟨z⟩ : ULift.{u} (Fin 3)) ∈
      ((ComposableArrows.mk₁ inc).obj
        (if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (σ.obj i).I then (1 : Fin 2) else 0)).I ↔ _
    by_cases h1 : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (σ.obj i).I
    · simp only [h1, ↓reduceIte]
      fin_cases z
      · simp [first, second, thickeningEndpointPath, SimplicialThickening.comp_I, (σ.obj i).left]
      · simp [first, second, thickeningEndpointPath, SimplicialThickening.comp_I, h1]
      · simp [first, second, thickeningEndpointPath, SimplicialThickening.comp_I, (σ.obj i).right]
    · simp only [h1, ↓reduceIte]
      fin_cases z
      · simp [direct, thickeningEndpointPath, (σ.obj i).left]
      · simp [direct, thickeningEndpointPath, h1]
      · simp [direct, thickeningEndpointPath, (σ.obj i).right]

private theorem hornConeOrdinalIso0_inv_0 :
    (hornConeOrdinalIso.{u} 0).inv.obj (triangleOrdinalVertex 0) =
      (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀ :=
  hornConeOrdinalIso_inv_old (n := 0) (0 : Fin 2)

private theorem hornConeOrdinalIso0_inv_1 :
    (hornConeOrdinalIso.{u} 0).inv.obj (triangleOrdinalVertex 1) =
      (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₁ :=
  hornConeOrdinalIso_inv_old (n := 0) (1 : Fin 2)

private theorem hornConeOrdinalIso0_hom_0 :
    (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
      triangleOrdinalVertex 0 := by
  rw [← hornConeOrdinalIso0_inv_0]
  exact congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
    F.obj (triangleOrdinalVertex 0)) (hornConeOrdinalIso 0).inv_hom_id

private theorem hornConeOrdinalIso0_hom_1 :
    (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₁) =
      triangleOrdinalVertex 1 := by
  rw [← hornConeOrdinalIso0_inv_1]
  exact congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
    F.obj (triangleOrdinalVertex 1)) (hornConeOrdinalIso 0).inv_hom_id

private theorem hornConeOrdinalIso0_hom_2 :
    (hornConeOrdinalIso.{u} 0).hom.obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) =
      triangleOrdinalVertex 2 := by
  rw [← hornConeOrdinalIso_inv_apex (n := 0)]
  exact congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
    F.obj (triangleOrdinalVertex 2)) (hornConeOrdinalIso 0).inv_hom_id

/-- The underlying simplicial set of `St⁺_{idI}(E)(v₀)` is isomorphic to `Δ[1]` via
`straighteningJoinedEdge (𝟙 Δ[1]) idI (𝟙 Δ[1])`. -/
def intervalStraighteningV₀ObjIso :
    (Δ[1] : SSet.{u}) ≅ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value intervalV₀ :=
  path02NerveIso ≪≫
    { hom := homMap (hornConeOrdinalIso.{u} 0).inv
        hornConeOrdinalIso0_inv_0 hornConeOrdinalIso_inv_apex
      inv := homMap (hornConeOrdinalIso.{u} 0).hom
        hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2
      hom_inv_id := by
        have h := homMap_comp (F := (hornConeOrdinalIso.{u} 0).inv)
          (G := (hornConeOrdinalIso.{u} 0).hom)
          (H := 𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌)) (hornConeOrdinalIso 0).inv_hom_id
          hornConeOrdinalIso0_inv_0 hornConeOrdinalIso_inv_apex
          hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2 rfl rfl
        exact h.trans (by simp [homMap]; rfl)
      inv_hom_id := by
        have h := homMap_comp (F := (hornConeOrdinalIso.{u} 0).hom)
          (G := (hornConeOrdinalIso.{u} 0).inv)
          (H := 𝟙 (coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI)) (hornConeOrdinalIso 0).hom_inv_id
          hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2
          hornConeOrdinalIso0_inv_0 hornConeOrdinalIso_inv_apex rfl rfl
        exact h.trans (by simp [homMap]; rfl) }

/-- The forward map of `intervalStraighteningV₀ObjIso` is literally the joined edge of `𝟙 Δ[1]`. -/
theorem intervalStraighteningV₀ObjIso_hom_eq_joinedEdge :
    intervalStraighteningV₀ObjIso.{u}.hom =
      straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (𝟙 (Δ[1] : SSet.{u})) ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value
          (by
            change straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)) = intervalV₀
            rw [Category.comp_id]
            change vertex coherentRealization coherentRealizationObjectsIso
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) = intervalV₀
            congr 1
            apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl)) := by
  have hlab : straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (𝟙 (Δ[1] : SSet.{u})) =
      intervalV₀ := by
    change straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)) = intervalV₀
    rw [Category.comp_id]
    change vertex coherentRealization coherentRealizationObjectsIso
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) = intervalV₀
    congr 1
    apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  rw [straighteningJoinedEdge_eq, coherentTriangleHomEdge, Category.assoc]
  have hcomp := homMap_comp
    (F := (coherentRealizationStdSimplexIso.{u}.inv.app ⦋2⦌))
    (G := straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI (𝟙 (Δ[1] : SSet.{u})))
    (H := (hornConeOrdinalIso.{u} 0).inv)
    (hornConeOrdinalIso_inv 0).symm
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2)
    rfl rfl
    (straighteningJoinedEdge_obj_source (𝟙 _) idI (𝟙 _))
    (straighteningJoinedEdge_obj_target (𝟙 _) idI (𝟙 _))
    (hornConeOrdinalIso0_inv_0.trans (congrArg _ hlab.symm))
    hornConeOrdinalIso_inv_apex
  have hhom : homMap (coherentRealizationStdSimplexIso.{u}.inv.app ⦋2⦌)
      (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl =
      (coherentRealizationStdSimplexIso.{u}.inv.app ⦋2⦌).map
        (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) := Category.comp_id _
  rw [hhom] at hcomp
  have hcast : homMap (hornConeOrdinalIso.{u} 0).inv
        (hornConeOrdinalIso0_inv_0.trans (congrArg _ hlab.symm)) hornConeOrdinalIso_inv_apex ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hlab) =
      homMap (hornConeOrdinalIso.{u} 0).inv hornConeOrdinalIso0_inv_0 hornConeOrdinalIso_inv_apex := by
    simp only [homMap, Category.assoc, eqToHom_trans]
  change thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide) ≫
    homMap (hornConeOrdinalIso.{u} 0).inv hornConeOrdinalIso0_inv_0 hornConeOrdinalIso_inv_apex = _
  rw [← hcast, ← hcomp, Category.assoc, Category.assoc]

/-- At `v₁`, the underlying simplicial set of `St⁺_{idI}(E)(v₁)` is terminal. -/
def isTerminal_intervalStraightening_v₁ :
    IsTerminal ((coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value intervalV₁) := by
  let e : ((coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value intervalV₁) ≅
      (triangleOrdinalVertex.{u} 1 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) :=
    { hom := homMap (hornConeOrdinalIso.{u} 0).hom
        hornConeOrdinalIso0_hom_1 hornConeOrdinalIso0_hom_2
      inv := homMap (hornConeOrdinalIso.{u} 0).inv
        hornConeOrdinalIso0_inv_1 hornConeOrdinalIso_inv_apex
      hom_inv_id := by
        have h := homMap_comp (F := (hornConeOrdinalIso.{u} 0).hom)
          (G := (hornConeOrdinalIso.{u} 0).inv)
          (H := 𝟙 (coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI)) (hornConeOrdinalIso 0).hom_inv_id
          hornConeOrdinalIso0_hom_1 hornConeOrdinalIso0_hom_2
          hornConeOrdinalIso0_inv_1 hornConeOrdinalIso_inv_apex rfl rfl
        exact h.trans (by simp [homMap]; rfl)
      inv_hom_id := by
        have h := homMap_comp (F := (hornConeOrdinalIso.{u} 0).inv)
          (G := (hornConeOrdinalIso.{u} 0).hom)
          (H := 𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌)) (hornConeOrdinalIso 0).inv_hom_id
          hornConeOrdinalIso0_inv_1 hornConeOrdinalIso_inv_apex
          hornConeOrdinalIso0_hom_1 hornConeOrdinalIso0_hom_2 rfl rfl
        exact h.trans (by simp [homMap]; rfl) }
  letI : Quiver.IsThin (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2) :=
    inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
  letI : Unique (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2) :=
    uniquePathOfAdjacent (by decide : (⟨1⟩ : ULift.{u} (Fin 3)) ≤ ⟨2⟩) fun ⟨z⟩ h1 _ ↦ by
      fin_cases z
      · exact absurd h1 (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact IsTerminal.ofIso isTerminal_nerve_of_unique e.symm

/-- Every marked simplicial set whose underlying simplicial set is terminal is isomorphic to
`Δ[0]♭`. -/
private def isoFlatPointOfIsTerminal {K : MarkedSSet.{u}} (hT : IsTerminal K.obj) :
    MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ≅ K where
  hom := (MarkedSSet.flatHomEquiv _ K).symm (hT.from (Δ[0] : SSet.{u}))
  inv :=
    { hom := stdSimplex.isTerminalObj₀.from K.obj
      map_mem := fun _ ↦ ⟨stdSimplex.obj₀Equiv.symm 0,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩ }
  hom_inv_id := MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := MarkedSSet.hom_ext (hT.hom_ext _ _)

/-- A 1-simplex of `Δ[1]` is either `𝟙 Δ[1]` or degenerate. -/
theorem edge_of_stdSimplex_one (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    f = 𝟙 (Δ[1] : SSet.{u}) ∨ ∃ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v = f := by
  let a := (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom
  match h0 : a 0, h1 : a 1 with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    right; refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0.symm
    · exact congrArg Fin.val h1.symm
  | ⟨0, _⟩, ⟨1, _⟩ =>
    left
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exfalso
    have hle : (a 0).val ≤ (a 1).val := a.monotone (by decide : (0 : Fin 2) ≤ 1)
    rw [h0, h1] at hle
    exact Nat.not_succ_le_zero 0 hle
  | ⟨1, _⟩, ⟨1, _⟩ =>
    right; refine ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0.symm
    · exact congrArg Fin.val h1.symm

private theorem sset_const_comp {X Y : SSet.{u}} (v : X _⦋0⦌) (f : X ⟶ Y) :
    (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) ≫ f = SSet.const (f.app (op ⦋0⦌) v) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro _
  exact ConcreteCategory.congr_hom (f.naturality ((unop d).const ⦋0⦌ 0).op) v

/-- The value of `St⁺_{idI}(Δ[1]♭)` at `v₀` is isomorphic in `MarkedSSet` to `Δ[1]♭`. -/
def intervalFlatStraighteningV₀Iso :
    MarkedSSet.flat.obj (Δ[1] : SSet.{u}) ≅
      ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).value intervalV₀ where
  hom :=
    { hom := intervalStraighteningV₀ObjIso.hom
      map_mem := fun {e} he ↦ by
        obtain ⟨v, rfl⟩ := he
        rw [sset_const_comp]
        exact ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).const_mem
          intervalV₀ _ }
  inv :=
    { hom := intervalStraighteningV₀ObjIso.inv
      map_mem := fun {e} he ↦ by
        obtain ⟨f, ⟨v, rfl⟩, g, rfl⟩ := he
        let w := straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)
        have hTerm : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] w) :=
          isTerminal_intervalCat_hom intervalV₀ w (Or.inl rfl)
        let s : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm v
        have hs : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ s := by
          rw [show s = SSet.const v from SSet.yonedaEquiv_symm_zero v, SSet.comp_const]
        have hdg : ∃ z, SSet.const z =
            (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex g
              (straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)) := by
          have hje : straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v) =
              SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
                straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v))) := by
            have hdeg := straighteningJoinedEdge_eq (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)
            have hrest :
                coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                  (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))) ≫
                  straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI s =
                straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v) := by
              rw [hs]
              exact straighteningJoinedSimplex_restrict (𝟙 (Δ[1] : SSet.{u})) idI
                (SimplexCategory.σ (0 : Fin 1)) s
            have h0obj : (coherentRealization.map (stdSimplex.map
                (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj
                (coherentTriangleVertex 0) = intervalV₀ := by
              rw [coherentTriangleVertex, ← intervalOrdinalIso_inv_zero]
              have hnat := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ intervalCat.{u} ↦
                F.obj (triangleOrdinalVertex 0))
                (coherentRealizationStdSimplexIso.{u}.inv.naturality
                  (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))
              exact hnat.symm
            have h2obj : (coherentRealization.map (stdSimplex.map
                (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj
                (coherentTriangleVertex 2) = intervalV₁ := by
              rw [coherentTriangleVertex, ← intervalOrdinalIso_inv_one]
              have hnat := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ intervalCat.{u} ↦
                F.obj (triangleOrdinalVertex 2))
                (coherentRealizationStdSimplexIso.{u}.inv.naturality
                  (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))
              exact hnat.symm
            have htr : coherentTriangleHomEdge.{u} ≫
                (coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                  (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).map
                  (coherentTriangleVertex 0) (coherentTriangleVertex 2) =
                stdSimplex.σ (0 : Fin 1) ≫
                  (stdSimplex.δ (1 : Fin 2) ≫ coherentTriangleHomEdge.{u} ≫
                    (coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).map
                      (coherentTriangleVertex 0) (coherentTriangleVertex 2)) := by
              have hT01 : IsTerminal
                  ((coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                    (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj (coherentTriangleVertex 0)
                    ⟶[SSet.{u}]
                   (coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                    (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj (coherentTriangleVertex 2)) := by
                rw [h0obj, h2obj]
                exact isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)
              exact hT01.hom_ext _ _
            have hsrc_s : (straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI s).obj
                ((coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                  (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj (coherentTriangleVertex 0)) =
                (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj
                  (straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)) :=
              (congrArg (fun F : coherentRealization.obj (Δ[2] : SSet.{u}) ⟶ _ ↦
                  F.obj (coherentTriangleVertex 0)) hrest).trans
                (straighteningJoinedEdge_obj_source (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v))
            have htgt_s : (straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI s).obj
                ((coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                  (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).obj (coherentTriangleVertex 2)) =
                coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI :=
              (congrArg (fun F : coherentRealization.obj (Δ[2] : SSet.{u}) ⟶ _ ↦
                  F.obj (coherentTriangleVertex 2)) hrest).trans
                (straighteningJoinedEdge_obj_target (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v))
            rw [hdeg]
            have hcomp := homMap_comp hrest rfl rfl hsrc_s htgt_s
              (straighteningJoinedEdge_obj_source (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v))
              (straighteningJoinedEdge_obj_target (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v))
            rw [← hcomp, ← Category.assoc]
            change (coherentTriangleHomEdge.{u} ≫ (_ ≫ 𝟙 _)) ≫ _ = _
            rw [Category.comp_id, htr, Category.assoc, Category.assoc]
            have hsc : ∀ (a : (Δ[0] : SSet.{u}) ⟶ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value w),
                stdSimplex.σ (0 : Fin 1) ≫ a = SSet.const (SSet.yonedaEquiv a) := fun a ↦ by
              have ha : a = SSet.const (SSet.yonedaEquiv a) :=
                (Equiv.symm_apply_apply SSet.yonedaEquiv a).symm.trans
                  (SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv a))
              exact (congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) ha).trans (SSet.comp_const _ _)
            have hpre := hsc (stdSimplex.δ (1 : Fin 2) ≫
              (coherentTriangleHomEdge.{u} ≫
                (coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
                  (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)))).map
                  (coherentTriangleVertex 0) (coherentTriangleVertex 2)) ≫
                homMap (straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI s) hsrc_s htgt_s)
            rw [hpre]
            congr 1
          rw [hje]
          let g0 : (Δ[0] : SSet.{u}) ⟶ (intervalV₀.{u} ⟶[SSet.{u}] w) := hTerm.from Δ[0]
          have hg : g = SSet.const (SSet.yonedaEquiv g0) := hTerm.hom_ext _ _
          rw [hg]
          let z0 : ((intervalV₀.{u} ⟶[SSet.{u}] w) ⊗
              (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value w) _⦋0⦌ :=
            (SSet.yonedaEquiv g0, SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
              straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)))
          have hlift : lift (SSet.const (SSet.yonedaEquiv g0) : (Δ[1] : SSet.{u}) ⟶ _)
              (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
                straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)))) =
              SSet.const z0 := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst, sset_const_comp]; rfl
            · rw [lift_snd, sset_const_comp]; rfl
          refine ⟨((coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).action
            intervalV₀ w).app (op ⦋0⦌) z0, ?_⟩
          change SSet.const _ = lift _ _ ≫ _
          rw [hlift, sset_const_comp]
          rfl
        obtain ⟨z, hz⟩ := hdg
        change (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex g
            (straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (SSet.const v)) ≫
            intervalStraighteningV₀ObjIso.inv ∈ (MarkedSSet.flat.obj (Δ[1] : SSet.{u})).marked
        rw [← hz, sset_const_comp]
        exact ⟨intervalStraighteningV₀ObjIso.{u}.inv.app (op ⦋0⦌) z, rfl⟩ }
  hom_inv_id := MarkedSSet.hom_ext intervalStraighteningV₀ObjIso.hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext intervalStraighteningV₀ObjIso.inv_hom_id

/-- The value of `St⁺_{idI}(Δ[1]♯)` at `v₀` is isomorphic in `MarkedSSet` to `Δ[1]♯`. -/
def intervalSharpStraighteningV₀Iso :
    MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ≅
      ((coherentMarkedStraighteningFunctor idI).obj intervalSharpOver).value intervalV₀ where
  hom :=
    { hom := intervalStraighteningV₀ObjIso.hom
      map_mem := fun {e} _ ↦ by
        rcases edge_of_stdSimplex_one e with rfl | ⟨v, rfl⟩
        · rw [Category.id_comp, intervalStraighteningV₀ObjIso_hom_eq_joinedEdge]
          have hm := straighteningJoinedEdge_mem
            (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) idI
            (f := 𝟙 (Δ[1] : SSet.{u})) trivial
          have hlab : straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (𝟙 (Δ[1] : SSet.{u})) =
              intervalV₀ := by
            change straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)) = intervalV₀
            rw [Category.comp_id]
            change vertex coherentRealization coherentRealizationObjectsIso
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) = intervalV₀
            congr 1
            apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          exact (SimplicialPresheaf.translateSimplex_identity _).symm.trans
            (SimplicialPresheaf.translateSimplex_cast hlab _ _) ▸
            straighteningTranslatedEdges_action _ _ _ _ hm
        · rw [sset_const_comp]
          exact ((coherentMarkedStraighteningFunctor idI).obj intervalSharpOver).const_mem
            intervalV₀ _ }
  inv :=
    { hom := intervalStraighteningV₀ObjIso.inv
      map_mem := fun _ ↦ trivial }
  hom_inv_id := MarkedSSet.hom_ext intervalStraighteningV₀ObjIso.hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext intervalStraighteningV₀ObjIso.inv_hom_id

/-- Lift a pushout square after applying a functor `F` to `IsColimit (F.mapCocone _)`. -/
private def isColimit_mapCocone_of_isPushout {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z}
    (hw : f ≫ inl = g ≫ inr) (hP : IsPushout (F.map f) (F.map g) (F.map inl) (F.map inr)) :
    IsColimit (F.mapCocone (PushoutCocone.mk inl inr hw)) where
  desc s := hP.desc (s.ι.app WalkingSpan.left) (s.ι.app WalkingSpan.right) (by
    have h1 := s.w WalkingSpan.Hom.fst
    have h2 := s.w WalkingSpan.Hom.snd
    exact h1.trans h2.symm)
  fac s := by
    rintro (_ | _ | _)
    · simp only [Functor.mapCocone_ι_app, PushoutCocone.mk_ι_app_zero, Functor.map_comp,
        Category.assoc]
      rw [hP.inl_desc]
      exact s.w WalkingSpan.Hom.fst
    · exact hP.inl_desc _ _ _
    · exact hP.inr_desc _ _ _
  uniq s m hm := hP.hom_ext
    ((hm WalkingSpan.left).trans (hP.inl_desc _ _ _).symm)
    ((hm WalkingSpan.right).trans (hP.inr_desc _ _ _).symm)

/-- The 1-pushout presentation of ANY marked diagram `F` on `I = C[Δ[1]]`. -/
theorem isPushout_intervalDiagram (F : MarkedSimplicialPresheafDiagram intervalCat.{u}) :
    let K₁ : MarkedSSet.{u} := F.value intervalV₁
    let K₀ : MarkedSSet.{u} := F.value intervalV₀
    let i₁ : (freeMarkedDiagramFunctor intervalV₁).obj K₁ ⟶ F :=
      (freeMarkedDiagramAdjunction intervalV₁).homEquiv K₁ F |>.symm (𝟙 K₁)
    let i₀ : (freeMarkedDiagramFunctor intervalV₀).obj K₀ ⟶ F :=
      (freeMarkedDiagramAdjunction intervalV₀).homEquiv K₀ F |>.symm (𝟙 K₀)
    let g_v₀v₁ : (freeMarkedDiagramFunctor intervalV₀).obj K₁ ⟶
        (freeMarkedDiagramFunctor intervalV₁).obj K₁ :=
      (freeMarkedDiagramAdjunction intervalV₀).homEquiv K₁ _ |>.symm
        (({ hom := (λ_ K₁.obj).inv ≫
              ((isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from (𝟙_ SSet.{u}) ▷
                K₁.obj)
            map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ } :
            K₁ ⟶ MarkedSSet.sharp.obj (intervalV₀.{u} ⟶[SSet.{u}] intervalV₁.{u}) ⊗ K₁) ≫
          eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₁ K₁ intervalV₀).symm)
    let a₀ : K₁ ⟶ K₀ :=
      (freeMarkedDiagramAdjunction intervalV₀).homEquiv K₁ F (g_v₀v₁ ≫ i₁)
    IsPushout g_v₀v₁ ((freeMarkedDiagramFunctor intervalV₀).map a₀) i₁ i₀ := by
  intro K₁ K₀ i₁ i₀ g_v₀v₁ a₀
  have hw : g_v₀v₁ ≫ i₁ = (freeMarkedDiagramFunctor intervalV₀).map a₀ ≫ i₀ := by
    apply ((freeMarkedDiagramAdjunction intervalV₀).homEquiv K₁ F).injective
    rw [Adjunction.homEquiv_naturality_left]
    change a₀ = a₀ ≫ (freeMarkedDiagramAdjunction intervalV₀).homEquiv K₀ F i₀
    rw [Equiv.apply_symm_apply, Category.comp_id]
  refine IsPushout.of_isColimit (MarkedSimplicialPresheafDiagram.isColimitOfEval
    (c := PushoutCocone.mk i₁ i₀ hw) (fun x ↦ ?_))
  rcases intervalCat_obj_psum x with rfl | rfl
  · -- At `v₀`: `g_v₀v₁(v₀)` and `i₀(v₀)` are both isomorphisms!
    have hg_iso : IsIso (MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀) := by
      have h0 : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] intervalV₀.{u}) :=
        isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl)
      have h1 : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] intervalV₁.{u}) :=
        isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)
      let eIso (w : intervalCat.{u}) (hTw : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] w)) :
          ((freeMarkedDiagramFunctor w).obj K₁).value intervalV₀ ≅ K₁ :=
        eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value w K₁ intervalV₀) ≪≫
        { hom := { hom := snd _ _, map_mem := fun he ↦ he.2 }
          inv :=
            { hom := (λ_ K₁.obj).inv ≫ (hTw.from (𝟙_ SSet.{u}) ▷ K₁.obj)
              map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ }
          hom_inv_id := MarkedSSet.hom_ext (by
            apply CartesianMonoidalCategory.hom_ext
            · exact hTw.hom_ext _ _
            · simp)
          inv_hom_id := MarkedSSet.hom_ext (by simp) }
      have heq_inv : (eIso intervalV₀ h0).inv ≫
          MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀ =
          (eIso intervalV₁ h1).inv := by
        apply MarkedSSet.hom_ext
        have hu := MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom
          intervalV₀ K₁ ((freeMarkedDiagramFunctor intervalV₁).obj K₁) g_v₀v₁
        have h1s : ((freeMarkedDiagramAdjunction intervalV₀).homEquiv K₁ _
            g_v₀v₁).hom = (eIso intervalV₁ h1).inv.hom := by
          dsimp only [g_v₀v₁, eIso]
          rw [Equiv.apply_symm_apply]
          have heq1 : (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from (𝟙_ SSet.{u}) =
              h1.from (𝟙_ SSet.{u}) := h1.hom_ext _ _
          exact congrArg (fun m ↦ ((λ_ K₁.obj).inv ≫ (m ▷ K₁.obj)) ≫
            (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₁ K₁ intervalV₀).symm).hom) heq1
        have h0eq : (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₁ intervalV₀).symm).hom =
            𝟙 _ := by
          rw [MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id]; rfl
        have heid : h0.from (𝟙_ SSet.{u}) = eId SSet.{u} intervalV₀ := h0.hom_ext _ _
        have hL : ((eIso intervalV₀ h0).inv ≫
            MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀).hom =
            (λ_ K₁.obj).inv ≫ (eId SSet.{u} intervalV₀ ▷ K₁.obj) ≫
              SimplicialPresheafDiagram.component g_v₀v₁.hom intervalV₀ := by
          have h' := congrArg (fun k ↦ (((λ_ K₁.obj).inv ≫ (h0.from (𝟙_ SSet.{u}) ▷ K₁.obj)) ≫ k) ≫
              (MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀).hom) h0eq
          have h'' := h'.trans (congrArg (fun m ↦ (λ_ K₁.obj).inv ≫ (m ▷ K₁.obj) ≫
              SimplicialPresheafDiagram.component g_v₀v₁.hom intervalV₀) heid)
          exact h''
        exact hL.trans (hu.symm.trans h1s)
      have heq : MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀ =
          (eIso intervalV₀ h0).hom ≫ (eIso intervalV₁ h1).inv := by
        rw [← heq_inv, Iso.hom_inv_id_assoc]
      rw [heq]
      infer_instance
    have hi₀_iso : IsIso (MarkedSimplicialPresheafDiagram.component i₀ intervalV₀) := by
      have h0 : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] intervalV₀.{u}) :=
        isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl)
      let eIdIso : K₀ ≅ ((freeMarkedDiagramFunctor intervalV₀).obj K₀).value intervalV₀ :=
        ({ hom :=
            { hom := (λ_ K₀.obj).inv ≫ (eId SSet.{u} intervalV₀ ▷ K₀.obj)
              map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ }
           inv := { hom := snd _ _, map_mem := fun {e} he ↦ he.2 }
           hom_inv_id := MarkedSSet.hom_ext (by simp)
           inv_hom_id := MarkedSSet.hom_ext (by
             apply CartesianMonoidalCategory.hom_ext
             · exact h0.hom_ext _ _
             · simp) } : K₀ ≅ MarkedSSet.sharp.obj (intervalV₀.{u} ⟶[SSet.{u}] intervalV₀.{u}) ⊗ K₀) ≪≫
        eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₀ intervalV₀).symm
      have hcomp : eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i₀ intervalV₀ = 𝟙 K₀ := by
        apply MarkedSSet.hom_ext
        have hu := MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom intervalV₀ K₀ F i₀
        have h1 : ((freeMarkedDiagramAdjunction intervalV₀).homEquiv K₀ F i₀).hom =
            𝟙 K₀.obj := by
          dsimp only [i₀]; rw [Equiv.apply_symm_apply]; rfl
        rw [h1] at hu
        have h0eq : (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₀ intervalV₀).symm).hom =
            𝟙 _ := by
          rw [MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id]; rfl
        have hstep : (((λ_ K₀.obj).inv ≫ (eId SSet.{u} intervalV₀ ▷ K₀.obj)) ≫
            (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₀ intervalV₀).symm).hom) ≫
            (MarkedSimplicialPresheafDiagram.component i₀ intervalV₀).hom =
            (λ_ K₀.obj).inv ≫ (eId SSet.{u} intervalV₀ ▷ K₀.obj) ≫
              SimplicialPresheafDiagram.component i₀.hom intervalV₀ := by
          have h' := congrArg (fun k ↦ (((λ_ K₀.obj).inv ≫ (eId SSet.{u} intervalV₀ ▷ K₀.obj)) ≫ k) ≫
              (MarkedSimplicialPresheafDiagram.component i₀ intervalV₀).hom) h0eq
          exact h'.trans (by simp only [Category.assoc]; rfl)
        exact hstep.trans hu.symm
      have : IsIso eIdIso.hom := Iso.isIso_hom eIdIso
      have : IsIso (eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i₀ intervalV₀) :=
        hcomp.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left eIdIso.hom _
    have hsq : CommSq
        (MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₀)
        (MarkedSimplicialPresheafDiagram.component ((freeMarkedDiagramFunctor intervalV₀).map a₀) intervalV₀)
        (MarkedSimplicialPresheafDiagram.component i₁ intervalV₀)
        (MarkedSimplicialPresheafDiagram.component i₀ intervalV₀) :=
      ⟨(MarkedSimplicialPresheafDiagram.component_comp _ _ _).symm.trans
        ((congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k intervalV₀) hw).trans
          (MarkedSimplicialPresheafDiagram.component_comp _ _ _))⟩
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀).map g_v₀v₁) := hg_iso
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀).map i₀) := hi₀_iso
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀) hw
      (IsPushout.of_horiz_isIso hsq)
  · -- At `v₁`: `((freeMarkedDiagramFunctor v₀).obj K)(v₁)` is initial, and `i₁(v₁)` is an isomorphism!
    have hInit1 : IsInitial (((freeMarkedDiagramFunctor intervalV₀).obj K₁).value intervalV₁) :=
      IsInitial.ofIso
        (IsInitial.ofUniqueHom
          (fun Y ↦
            { hom := (isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).to Y.obj
              map_mem := fun {e} _ ↦
                (((isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).to
                  (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app
                    (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).property.elim })
          (fun Y m ↦ MarkedSSet.hom_ext
            ((isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).hom_ext _ _)))
        (eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₁ intervalV₁).symm)
    have hInit0 : IsInitial (((freeMarkedDiagramFunctor intervalV₀).obj K₀).value intervalV₁) :=
      IsInitial.ofIso
        (IsInitial.ofUniqueHom
          (fun Y ↦
            { hom := (isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).to Y.obj
              map_mem := fun {e} _ ↦
                (((isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).to
                  (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app
                    (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).property.elim })
          (fun Y m ↦ MarkedSSet.hom_ext
            ((isInitial_tensor_left isInitial_intervalCat_hom_v₁_v₀).hom_ext _ _)))
        (eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₀ K₀ intervalV₁).symm)
    have hf_iso : IsIso (MarkedSimplicialPresheafDiagram.component
        ((freeMarkedDiagramFunctor intervalV₀).map a₀) intervalV₁) :=
      ⟨⟨hInit0.to _, hInit1.hom_ext _ _, hInit0.hom_ext _ _⟩⟩
    have hi₁_iso : IsIso (MarkedSimplicialPresheafDiagram.component i₁ intervalV₁) := by
      have h1 : IsTerminal (intervalV₁.{u} ⟶[SSet.{u}] intervalV₁.{u}) :=
        isTerminal_intervalCat_hom intervalV₁ intervalV₁ (Or.inr rfl)
      let eIdIso : K₁ ≅ ((freeMarkedDiagramFunctor intervalV₁).obj K₁).value intervalV₁ :=
        ({ hom :=
            { hom := (λ_ K₁.obj).inv ≫ (eId SSet.{u} intervalV₁ ▷ K₁.obj)
              map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ }
           inv := { hom := snd _ _, map_mem := fun {e} he ↦ he.2 }
           hom_inv_id := MarkedSSet.hom_ext (by simp)
           inv_hom_id := MarkedSSet.hom_ext (by
             apply CartesianMonoidalCategory.hom_ext
             · exact h1.hom_ext _ _
             · simp) } : K₁ ≅ MarkedSSet.sharp.obj (intervalV₁.{u} ⟶[SSet.{u}] intervalV₁.{u}) ⊗ K₁) ≪≫
        eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₁ K₁ intervalV₁).symm
      have hcomp : eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i₁ intervalV₁ = 𝟙 K₁ := by
        apply MarkedSSet.hom_ext
        have hu := MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom intervalV₁ K₁ F i₁
        have h1' : ((freeMarkedDiagramAdjunction intervalV₁).homEquiv K₁ F i₁).hom =
            𝟙 K₁.obj := by
          dsimp only [i₁]; rw [Equiv.apply_symm_apply]; rfl
        rw [h1'] at hu
        have h0eq : (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₁ K₁ intervalV₁).symm).hom =
            𝟙 _ := by
          rw [MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id]; rfl
        have hstep : (((λ_ K₁.obj).inv ≫ (eId SSet.{u} intervalV₁ ▷ K₁.obj)) ≫
            (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value intervalV₁ K₁ intervalV₁).symm).hom) ≫
            (MarkedSimplicialPresheafDiagram.component i₁ intervalV₁).hom =
            (λ_ K₁.obj).inv ≫ (eId SSet.{u} intervalV₁ ▷ K₁.obj) ≫
              SimplicialPresheafDiagram.component i₁.hom intervalV₁ := by
          have h' := congrArg (fun k ↦ (((λ_ K₁.obj).inv ≫ (eId SSet.{u} intervalV₁ ▷ K₁.obj)) ≫ k) ≫
              (MarkedSimplicialPresheafDiagram.component i₁ intervalV₁).hom) h0eq
          exact h'.trans (by simp only [Category.assoc]; rfl)
        exact hstep.trans hu.symm
      have : IsIso eIdIso.hom := Iso.isIso_hom eIdIso
      have : IsIso (eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i₁ intervalV₁) :=
        hcomp.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left eIdIso.hom _
    have hsq : CommSq
        (MarkedSimplicialPresheafDiagram.component g_v₀v₁ intervalV₁)
        (MarkedSimplicialPresheafDiagram.component ((freeMarkedDiagramFunctor intervalV₀).map a₀) intervalV₁)
        (MarkedSimplicialPresheafDiagram.component i₁ intervalV₁)
        (MarkedSimplicialPresheafDiagram.component i₀ intervalV₁) :=
      ⟨(MarkedSimplicialPresheafDiagram.component_comp _ _ _).symm.trans
        ((congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k intervalV₁) hw).trans
          (MarkedSimplicialPresheafDiagram.component_comp _ _ _))⟩
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt intervalV₁).map
        ((freeMarkedDiagramFunctor intervalV₀).map a₀)) := hf_iso
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt intervalV₁).map i₁) := hi₁_iso
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt intervalV₁) hw
      (IsPushout.of_vert_isIso hsq)

/-- `extendExteriorProductComparison φ φ'` is an isomorphism on `St⁺_{idI}(E) ⊠ St⁺_{idI}(E')`
for all `E, E' ∈ {intervalFlatOver, intervalSharpOver}` and arbitrary `φ, φ'`. -/
theorem isIso_extendExteriorProductComparison_interval
    {B B' : SmallSimplicialCategory.{u}} (φ : intervalCat.{u} ⟶ B) (φ' : intervalCat.{u} ⟶ B')
    (E E' : MarkedSSetOver (Δ[1] : SSet.{u})) :
    IsIso (MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ'
      ((coherentMarkedStraighteningFunctor idI).obj E)
      ((coherentMarkedStraighteningFunctor idI).obj E')) := by
  have hfree (c : intervalCat.{u}) (K : MarkedSSet.{u}) :
      IsIso (MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ'
        ((freeMarkedDiagramFunctor c).obj K)
        ((coherentMarkedStraighteningFunctor idI).obj E')) := by
    have := MarkedSimplicialPresheafDiagram.isIso_extendExteriorProductComparison_free φ φ' c
    exact MarkedSimplicialPresheafDiagram.isIso_extendExteriorProductComparison_of_isPushout_right φ φ'
      ((freeMarkedDiagramFunctor c).obj K)
      (isPushout_intervalDiagram ((coherentMarkedStraighteningFunctor idI).obj E'))
  have := hfree
  exact MarkedSimplicialPresheafDiagram.isIso_extendExteriorProductComparison_of_isPushout_left φ φ'
    (isPushout_intervalDiagram ((coherentMarkedStraighteningFunctor idI).obj E))
    ((coherentMarkedStraighteningFunctor idI).obj E')

/-! ### Section 3: Latching pushout decomposition on `I × I` -/

section IProdILatching

/-- Every object of `I × I` is one of the four corners. -/
private theorem II_obj_cases (x : II.{u}) :
    x = p00 ∨ x = p01 ∨ x = p10 ∨ x = p11 := by
  rcases x with ⟨x1, x2⟩
  rcases intervalCat_obj_cases x1 with rfl | rfl <;>
    rcases intervalCat_obj_cases x2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private def II_obj_psum (x : II.{u}) :
    PSum (x = p00) (PSum (x = p01) (PSum (x = p10) (x = p11))) := by
  rcases x with ⟨x1, x2⟩
  rcases intervalCat_obj_psum x1 with rfl | rfl <;>
    rcases intervalCat_obj_psum x2 with rfl | rfl
  · exact PSum.inl rfl
  · exact PSum.inr (PSum.inl rfl)
  · exact PSum.inr (PSum.inr (PSum.inl rfl))
  · exact PSum.inr (PSum.inr (PSum.inr rfl))

/-- For any `x, y : II` with `IsTerminal (x ⟶[SSet] y)` and any `K : MarkedSSet`, the canonical
map `(freeMarkedDiagramFunctor x).obj K ⟶ (freeMarkedDiagramFunctor y).obj K`. -/
private def freeCornerMap {x y : II.{u}} (hT : IsTerminal (x ⟶[SSet.{u}] y)) (K : MarkedSSet.{u}) :
    (freeMarkedDiagramFunctor x).obj K ⟶
      (freeMarkedDiagramFunctor y).obj K :=
  ((freeMarkedDiagramAdjunction x).homEquiv K _).symm
    (({ hom := (λ_ K.obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ K.obj)
        map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ } :
        K ⟶ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ K) ≫
      eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value y K x).symm)

/-- Evaluation of `((freeMarkedDiagramFunctor c).obj K)` at `z` is initial when `z ⟶ c` is initial. -/
private def isInitial_free_eval {B : SmallSimplicialCategory.{u}} {c z : B}
    (hI : IsInitial (z ⟶[SSet.{u}] c)) (K : MarkedSSet.{u}) :
    IsInitial (((freeMarkedDiagramFunctor c).obj K).value z) :=
  IsInitial.ofIso
    (IsInitial.ofUniqueHom
      (fun Y ↦
        { hom := (isInitial_tensor_left hI).to Y.obj
          map_mem := fun {e} _ ↦
            (((isInitial_tensor_left hI).to (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app (op ⦋0⦌)
              (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).property.elim })
      (fun _ _ ↦ MarkedSSet.hom_ext ((isInitial_tensor_left hI).hom_ext _ _)))
    (eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value c K z).symm)

/-- The counit `((freeMarkedDiagramFunctor c).obj (F.value c)) ⟶ F` evaluated at `c` is an isomorphism when
`c ⟶ c` is terminal. -/
private theorem isIso_freeCounit_eval {B : SmallSimplicialCategory.{u}} (c : B)
    (hT : IsTerminal (c ⟶[SSet.{u}] c)) (F : MarkedSimplicialPresheafDiagram B) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      (((freeMarkedDiagramAdjunction c).homEquiv (F.value c) F).symm
        (𝟙 (F.value c))) c) := by
  let i := ((freeMarkedDiagramAdjunction c).homEquiv (F.value c) F).symm
    (𝟙 (F.value c))
  let eIdIso : F.value c ≅ ((freeMarkedDiagramFunctor c).obj (F.value c)).value c :=
    ({ hom :=
        { hom := (λ_ (F.value c).obj).inv ≫ (eId SSet.{u} c ▷ (F.value c).obj)
          map_mem := fun {e} he ↦ ⟨trivial, by simpa [Category.assoc] using he⟩ }
       inv := { hom := snd _ _, map_mem := fun he ↦ he.2 }
       hom_inv_id := MarkedSSet.hom_ext (by simp)
       inv_hom_id := MarkedSSet.hom_ext (by
         apply CartesianMonoidalCategory.hom_ext
         · exact hT.hom_ext _ _
         · simp) } : F.value c ≅ MarkedSSet.sharp.obj (c ⟶[SSet.{u}] c) ⊗ F.value c) ≪≫
    eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value c (F.value c) c).symm
  have hcomp : eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i c = 𝟙 (F.value c) := by
    apply MarkedSSet.hom_ext
    have hu := MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom c (F.value c) F i
    have h1 : ((freeMarkedDiagramAdjunction c).homEquiv (F.value c) F i).hom =
        𝟙 (F.value c).obj := by
      dsimp only [i]; rw [Equiv.apply_symm_apply]; rfl
    rw [h1] at hu
    have h0eq : (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value c (F.value c) c).symm).hom =
        𝟙 _ := by
      rw [MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id]; rfl
    have hstep : (((λ_ (F.value c).obj).inv ≫ (eId SSet.{u} c ▷ (F.value c).obj)) ≫
        (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value c (F.value c) c).symm).hom) ≫
        (MarkedSimplicialPresheafDiagram.component i c).hom =
        (λ_ (F.value c).obj).inv ≫ (eId SSet.{u} c ▷ (F.value c).obj) ≫
          SimplicialPresheafDiagram.component i.hom c := by
      have h' := congrArg (fun k ↦ (((λ_ (F.value c).obj).inv ≫ (eId SSet.{u} c ▷ (F.value c).obj)) ≫ k) ≫
          (MarkedSimplicialPresheafDiagram.component i c).hom) h0eq
      exact h'.trans (by simp only [Category.assoc]; rfl)
    exact hstep.trans hu.symm
  have : IsIso eIdIso.hom := Iso.isIso_hom eIdIso
  have : IsIso (eIdIso.hom ≫ MarkedSimplicialPresheafDiagram.component i c) :=
    hcomp.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left eIdIso.hom _

/-- The discrete coordinate `(i, j) ∈ Bool × Bool` of an object of `I × I`. -/
def cornerIdx (x : II.{u}) : Bool × Bool :=
  ((intervalOrdinalIso.hom.obj x.1).as.down == 1,
   (intervalOrdinalIso.hom.obj x.2).as.down == 1)

private theorem cornerIdx_p00 : cornerIdx p00.{u} = (false, false) := by
  dsimp only [cornerIdx, p00]
  rw [intervalOrdinalIso_hom_v₀]
  rfl

private theorem cornerIdx_p01 : cornerIdx p01.{u} = (false, true) := by
  dsimp only [cornerIdx, p01]
  rw [intervalOrdinalIso_hom_v₀, intervalOrdinalIso_hom_v₁]
  rfl

private theorem cornerIdx_p10 : cornerIdx p10.{u} = (true, false) := by
  dsimp only [cornerIdx, p10]
  rw [intervalOrdinalIso_hom_v₀, intervalOrdinalIso_hom_v₁]
  rfl

private theorem cornerIdx_p11 : cornerIdx p11.{u} = (true, true) := by
  dsimp only [cornerIdx, p11]
  rw [intervalOrdinalIso_hom_v₁]
  rfl

/-- Value of the 4-corner diagram at a Bool-pair coordinate. -/
private def cornerVal (K00 K01 K10 K11 : MarkedSSet.{u}) (c : Bool × Bool) : MarkedSSet.{u} :=
  match c with
  | (false, false) => K00
  | (false, true) => K01
  | (true, false) => K10
  | (true, true) => K11

/-- Given a commuting square in `MarkedSSet`, build the corresponding diagram value on `I × I`. -/
private def diagramOnIIVal (K00 K01 K10 K11 : MarkedSSet.{u}) (x : II.{u}) : MarkedSSet.{u} :=
  cornerVal K00 K01 K10 K11 (cornerIdx x)

private def isInitial_of_fst_true_false {x y : II.{u}}
    (hx : (cornerIdx x).1 = true) (hy : (cornerIdx y).1 = false) :
    IsInitial (x ⟶[SSet.{u}] y) := by
  have hx1 : x.1 = intervalV₁ := by
    rcases intervalCat_obj_cases x.1 with h | h
    · exfalso; dsimp only [cornerIdx] at hx; rw [h, intervalOrdinalIso_hom_v₀] at hx; exact absurd hx (by decide)
    · exact h
  have hy1 : y.1 = intervalV₀ := by
    rcases intervalCat_obj_cases y.1 with h | h
    · exact h
    · exfalso; dsimp only [cornerIdx] at hy; rw [h, intervalOrdinalIso_hom_v₁] at hy; exact absurd hy (by decide)
  exact isInitial_IProdI_hom_fst hx1 hy1

private def isInitial_of_snd_true_false {x y : II.{u}}
    (hx : (cornerIdx x).2 = true) (hy : (cornerIdx y).2 = false) :
    IsInitial (x ⟶[SSet.{u}] y) := by
  have hx2 : x.2 = intervalV₁ := by
    rcases intervalCat_obj_cases x.2 with h | h
    · exfalso; dsimp only [cornerIdx] at hx; rw [h, intervalOrdinalIso_hom_v₀] at hx; exact absurd hx (by decide)
    · exact h
  have hy2 : y.2 = intervalV₀ := by
    rcases intervalCat_obj_cases y.2 with h | h
    · exact h
    · exfalso; dsimp only [cornerIdx] at hy; rw [h, intervalOrdinalIso_hom_v₁] at hy; exact absurd hy (by decide)
  exact isInitial_IProdI_hom_snd hx2 hy2

private def diagramOnIIActionAux {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (x y : II.{u}) (cx cy : Bool × Bool) (hx : cornerIdx x = cx) (hy : cornerIdx y = cy) :
    (x ⟶[SSet.{u}] y) ⊗ (cornerVal K00 K01 K10 K11 cy).obj ⟶
      (cornerVal K00 K01 K10 K11 cx).obj :=
  match cx, cy, hx, hy with
  | (false, false), (false, false), _, _ => snd _ _
  | (false, false), (false, true), _, _ => snd _ _ ≫ b01.hom
  | (false, false), (true, false), _, _ => snd _ _ ≫ b10.hom
  | (false, false), (true, true), _, _ => snd _ _ ≫ a01.hom ≫ b01.hom
  | (false, true), (false, false), hx, hy =>
    (isInitial_tensor_left (isInitial_of_snd_true_false (congrArg Prod.snd hx) (congrArg Prod.snd hy))).to _
  | (false, true), (false, true), _, _ => snd _ _
  | (false, true), (true, false), hx, hy =>
    (isInitial_tensor_left (isInitial_of_snd_true_false (congrArg Prod.snd hx) (congrArg Prod.snd hy))).to _
  | (false, true), (true, true), _, _ => snd _ _ ≫ a01.hom
  | (true, false), (false, false), hx, hy =>
    (isInitial_tensor_left (isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy))).to _
  | (true, false), (false, true), hx, hy =>
    (isInitial_tensor_left (isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy))).to _
  | (true, false), (true, false), _, _ => snd _ _
  | (true, false), (true, true), _, _ => snd _ _ ≫ a10.hom
  | (true, true), (false, false), hx, hy =>
    (isInitial_tensor_left (isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy))).to _
  | (true, true), (false, true), hx, hy =>
    (isInitial_tensor_left (isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy))).to _
  | (true, true), (true, false), hx, hy =>
    (isInitial_tensor_left (isInitial_of_snd_true_false (congrArg Prod.snd hx) (congrArg Prod.snd hy))).to _
  | (true, true), (true, true), _, _ => snd _ _

/-- The unique transition map `val y ⟶ val x` in the commuting square `(K00, K01, K10, K11)` when
`cornerIdx x ≤ cornerIdx y`, or the unique map from an initial Hom otherwise. -/
private def diagramOnIIAction {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (x y : II.{u}) :
    (x ⟶[SSet.{u}] y) ⊗ (diagramOnIIVal K00 K01 K10 K11 y).obj ⟶
      (diagramOnIIVal K00 K01 K10 K11 x).obj :=
  diagramOnIIActionAux a01 a10 b01 b10 x y (cornerIdx x) (cornerIdx y) rfl rfl

private theorem sset_action_id_snd {A X : SSet.{u}} (e : 𝟙_ SSet.{u} ⟶ A) :
    (λ_ X).inv ≫ (e ▷ X) ≫ snd A X = 𝟙 X := by
  simp

private theorem sset_action_comp_snd {A B C X Y Z : SSet.{u}}
    (m : A ⊗ B ⟶ C) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hfg : f ≫ g = h) :
    (α_ A B X).inv ≫ (m ▷ X) ≫ snd C X ≫ h =
      (A ◁ (snd B X ≫ f)) ≫ snd A Y ≫ g := by
  simp only [Category.assoc, whiskerRight_snd_assoc, associator_inv_snd_assoc,
    whiskerLeft_snd_assoc, ← hfg]

private theorem sset_action_comp_snd_id_id {A B C X : SSet.{u}} (m : A ⊗ B ⟶ C) :
    (α_ A B X).inv ≫ (m ▷ X) ≫ snd C X = (A ◁ snd B X) ≫ snd A X := by
  simpa only [Category.comp_id] using sset_action_comp_snd m (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _)

private theorem sset_action_comp_snd_id_left {A B C X Y : SSet.{u}} (m : A ⊗ B ⟶ C) (g : X ⟶ Y) :
    (α_ A B X).inv ≫ (m ▷ X) ≫ snd C X ≫ g = (A ◁ snd B X) ≫ snd A X ≫ g := by
  simpa only [Category.comp_id] using sset_action_comp_snd m (𝟙 X) g g (Category.id_comp _)

private theorem sset_action_comp_snd_id_right {A B C X Y : SSet.{u}} (m : A ⊗ B ⟶ C) (f : X ⟶ Y) :
    (α_ A B X).inv ≫ (m ▷ X) ≫ snd C X ≫ f = (A ◁ (snd B X ≫ f)) ≫ snd A Y := by
  simpa only [Category.comp_id] using sset_action_comp_snd m f (𝟙 Y) f (Category.comp_id _)

private theorem diagramOnII_action_id_aux {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (x : II.{u}) (cx : Bool × Bool) (hx : cornerIdx x = cx) :
    (λ_ (cornerVal K00 K01 K10 K11 cx).obj).inv ≫
      (eId SSet.{u} x ▷ (cornerVal K00 K01 K10 K11 cx).obj) ≫
      diagramOnIIActionAux a01 a10 b01 b10 x x cx cx hx hx =
    𝟙 (cornerVal K00 K01 K10 K11 cx).obj := by
  rcases cx with ⟨bx1, bx2⟩
  cases bx1 <;> cases bx2 <;> exact sset_action_id_snd (eId SSet.{u} x)

private theorem diagramOnII_action_id {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00) (x : II.{u}) :
    (λ_ (diagramOnIIVal K00 K01 K10 K11 x).obj).inv ≫
      (eId SSet.{u} x ▷ (diagramOnIIVal K00 K01 K10 K11 x).obj) ≫
      diagramOnIIAction a01 a10 b01 b10 x x =
    𝟙 (diagramOnIIVal K00 K01 K10 K11 x).obj :=
  diagramOnII_action_id_aux a01 a10 b01 b10 x (cornerIdx x) rfl

private theorem diagramOnII_action_comp_aux {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) (x y z : II.{u})
    (cx cy cz : Bool × Bool) (hx : cornerIdx x = cx) (hy : cornerIdx y = cy)
    (hz : cornerIdx z = cz) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (cornerVal K00 K01 K10 K11 cz).obj).inv ≫
      (eComp SSet.{u} x y z ▷ (cornerVal K00 K01 K10 K11 cz).obj) ≫
      diagramOnIIActionAux a01 a10 b01 b10 x z cx cz hx hz =
    ((x ⟶[SSet.{u}] y) ◁ diagramOnIIActionAux a01 a10 b01 b10 y z cy cz hy hz) ≫
      diagramOnIIActionAux a01 a10 b01 b10 x y cx cy hx hy := by
  have hw' : a01.hom ≫ b01.hom = a10.hom ≫ b10.hom := congrArg MarkedSSet.Hom.hom hw
  rcases cx with ⟨x1, x2⟩; rcases cy with ⟨y1, y2⟩; rcases cz with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2
  all_goals
    first
    | exact (isInitial_tensor_left
        (isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy))).hom_ext _ _
    | exact (isInitial_tensor_left
        (isInitial_of_snd_true_false (congrArg Prod.snd hx) (congrArg Prod.snd hy))).hom_ext _ _
    | exact (isInitial_tensor_right (isInitial_tensor_left
        (isInitial_of_fst_true_false (congrArg Prod.fst hy) (congrArg Prod.fst hz)))).hom_ext _ _
    | exact (isInitial_tensor_right (isInitial_tensor_left
        (isInitial_of_snd_true_false (congrArg Prod.snd hy) (congrArg Prod.snd hz)))).hom_ext _ _
    | (dsimp only [diagramOnIIActionAux];
       first
       | exact sset_action_comp_snd_id_id (eComp SSet.{u} x y z)
       | exact sset_action_comp_snd_id_left (eComp SSet.{u} x y z) _
       | exact sset_action_comp_snd (eComp SSet.{u} x y z) _ _ _ hw'.symm)

private theorem diagramOnII_action_comp {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) (x y z : II.{u}) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (diagramOnIIVal K00 K01 K10 K11 z).obj).inv ≫
      (eComp SSet.{u} x y z ▷ (diagramOnIIVal K00 K01 K10 K11 z).obj) ≫
      diagramOnIIAction a01 a10 b01 b10 x z =
    ((x ⟶[SSet.{u}] y) ◁ diagramOnIIAction a01 a10 b01 b10 y z) ≫
      diagramOnIIAction a01 a10 b01 b10 x y :=
  diagramOnII_action_comp_aux a01 a10 b01 b10 hw x y z (cornerIdx x) (cornerIdx y) (cornerIdx z)
    rfl rfl rfl

private theorem diagramOnII_action_mem_aux {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    {x y : II.{u}} (cx cy : Bool × Bool) (hx : cornerIdx x = cx) (hy : cornerIdx y = cy)
    (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    {e : (Δ[1] : SSet.{u}) ⟶ (cornerVal K00 K01 K10 K11 cy).obj}
    (he : e ∈ (cornerVal K00 K01 K10 K11 cy).marked) :
    lift g e ≫ diagramOnIIActionAux a01 a10 b01 b10 x y cx cy hx hy ∈
      (cornerVal K00 K01 K10 K11 cx).marked := by
  rcases cx with ⟨x1, x2⟩; rcases cy with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals
    first
    | exact (((isInitial_of_fst_true_false (congrArg Prod.fst hx) (congrArg Prod.fst hy)).to
        (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app (op ⦋0⦌)
        (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).property.elim
    | exact (((isInitial_of_snd_true_false (congrArg Prod.snd hx) (congrArg Prod.snd hy)).to
        (⊥ : (𝟙_ SSet.{u}).Subcomplex).toSSet).app (op ⦋0⦌)
        (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).property.elim
    | (dsimp only [diagramOnIIActionAux, cornerVal] at he ⊢;
       simp only [lift_snd, lift_snd_assoc];
       first
       | exact he
       | exact b01.map_mem he
       | exact b10.map_mem he
       | exact a01.map_mem he
       | exact a10.map_mem he
       | exact (a01 ≫ b01).map_mem he)

private theorem diagramOnII_action_mem {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    {x y : II.{u}} (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    {e : (Δ[1] : SSet.{u}) ⟶ (diagramOnIIVal K00 K01 K10 K11 y).obj}
    (he : e ∈ (diagramOnIIVal K00 K01 K10 K11 y).marked) :
    lift g e ≫ diagramOnIIAction a01 a10 b01 b10 x y ∈
      (diagramOnIIVal K00 K01 K10 K11 x).marked :=
  diagramOnII_action_mem_aux a01 a10 b01 b10 (cornerIdx x) (cornerIdx y) rfl rfl g he

private def diagramOnIIPresheaf {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) : SimplicialPresheaf II.{u} :=
  SimplicialPresheaf.ofAction
    (fun x ↦ (diagramOnIIVal K00 K01 K10 K11 x).obj)
    (diagramOnIIAction a01 a10 b01 b10)
    (diagramOnII_action_id a01 a10 b01 b10)
    (diagramOnII_action_comp a01 a10 b01 b10 hw)

private theorem diagramOnIIPresheaf_action {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) (x y : II.{u}) :
    (diagramOnIIPresheaf a01 a10 b01 b10 hw).action x y =
      diagramOnIIAction a01 a10 b01 b10 x y :=
  SimplicialPresheaf.ofAction_action _ _ _ _ x y

/-- The marked diagram on `I × I` determined by a commuting square in `MarkedSSet`. -/
private def diagramOnII {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) : MarkedSimplicialPresheafDiagram II.{u} where
  diagram := ⟨diagramOnIIPresheaf a01 a10 b01 b10 hw⟩
  marked := fun x ↦ (diagramOnIIVal K00 K01 K10 K11 x).marked
  const_mem := fun x v ↦ (diagramOnIIVal K00 K01 K10 K11 x).const_mem v
  action_mem := fun {x y} g {e} he ↦ by
    have hact := diagramOnIIPresheaf_action a01 a10 b01 b10 hw x y
    exact (congrArg (fun k ↦ lift g e ≫ k ∈ (diagramOnIIVal K00 K01 K10 K11 x).marked) hact).mpr
      (diagramOnII_action_mem a01 a10 b01 b10 g he)

private theorem diagramOnII_value {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    (hw : a01 ≫ b01 = a10 ≫ b10) (x : II.{u}) :
    (diagramOnII a01 a10 b01 b10 hw).value x = cornerVal K00 K01 K10 K11 (cornerIdx x) :=
  rfl

/-- For any diagram `F` on `I × I` and `x, y : II` with `IsTerminal (x ⟶[SSet] y)`, the unique
action map `F(y) ⟶ F(x)` in `MarkedSSet`. -/
def cornerAction (F : MarkedSimplicialPresheafDiagram II.{u}) {x y : II.{u}}
    (hT : IsTerminal (x ⟶[SSet.{u}] y)) : F.value y ⟶ F.value x where
  hom := (λ_ (F.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (F.value y).obj) ≫
    F.diagram.presheaf.action x y
  map_mem := fun {e} he ↦ by
    have hcomp : e ≫ (λ_ (F.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (F.value y).obj) =
        lift (hT.from (Δ[1] : SSet.{u})) e := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hT.hom_ext _ _
      · simp
    have heq : e ≫ (λ_ (F.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (F.value y).obj) ≫
        F.diagram.presheaf.action x y =
        lift (hT.from (Δ[1] : SSet.{u})) e ≫ F.diagram.presheaf.action x y :=
      (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ F.diagram.presheaf.action x y)
            ((Category.assoc _ _ _).trans hcomp)))
    exact heq.symm ▸ F.action_mem (hT.from (Δ[1] : SSet.{u})) he

private theorem cornerAction_comp (F : MarkedSimplicialPresheafDiagram II.{u}) {x y z : II.{u}}
    (hxy : IsTerminal (x ⟶[SSet.{u}] y)) (hyz : IsTerminal (y ⟶[SSet.{u}] z))
    (hxz : IsTerminal (x ⟶[SSet.{u}] z)) :
    cornerAction F hyz ≫ cornerAction F hxy = cornerAction F hxz := by
  apply MarkedSSet.hom_ext
  dsimp only [cornerAction, MarkedSSet.comp_hom]
  have hcomp := F.diagram.presheaf.action_comp x y z
  have h1 : (λ_ (F.value z).obj).inv ≫ (hxz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) =
      (λ_ (F.value z).obj).inv ≫
        (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
        ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj))) ≫
        (α_ _ _ _).inv ≫ (eComp SSet.{u} x y z ▷ (F.value z).obj) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hxz.hom_ext _ _
    · simp
  have hR : ((λ_ (F.value z).obj).inv ≫ (hxz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj)) ≫
      F.diagram.presheaf.action x z =
      (λ_ (F.value z).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
        ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
          F.diagram.presheaf.action y z)) ≫ F.diagram.presheaf.action x y := by
    calc _ = ((λ_ (F.value z).obj).inv ≫
              (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
              ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj))) ≫
              (α_ _ _ _).inv ≫ (eComp SSet.{u} x y z ▷ (F.value z).obj)) ≫
            F.diagram.presheaf.action x z :=
          congrArg (· ≫ F.diagram.presheaf.action x z) h1
      _ = (λ_ (F.value z).obj).inv ≫
            (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
            ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj))) ≫
            ((α_ _ _ _).inv ≫ (eComp SSet.{u} x y z ▷ (F.value z).obj) ≫
              F.diagram.presheaf.action x z) := by simp only [Category.assoc]
      _ = (λ_ (F.value z).obj).inv ≫
            (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
            ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj))) ≫
            (((x ⟶[SSet.{u}] y) ◁ F.diagram.presheaf.action y z) ≫ F.diagram.presheaf.action x y) :=
          congrArg ((λ_ (F.value z).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
            ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj))) ≫ ·) hcomp
      _ = _ := by
          simp only [Category.assoc, whiskerLeft_comp]
  have hpre : ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
        F.diagram.presheaf.action y z) ≫
      (λ_ (F.value y).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value y).obj) =
      (λ_ (F.value z).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
        ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
          F.diagram.presheaf.action y z)) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hxy.hom_ext _ _
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  calc _ = (((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
              F.diagram.presheaf.action y z) ≫
            (λ_ (F.value y).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value y).obj)) ≫
          F.diagram.presheaf.action x y := by simp only [Category.assoc]
    _ = ((λ_ (F.value z).obj).inv ≫ (hxy.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
            ((x ⟶[SSet.{u}] y) ◁ ((λ_ (F.value z).obj).inv ≫ (hyz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj) ≫
              F.diagram.presheaf.action y z))) ≫
          F.diagram.presheaf.action x y := congrArg (· ≫ F.diagram.presheaf.action x y) hpre
    _ = ((λ_ (F.value z).obj).inv ≫ (hxz.from (𝟙_ SSet.{u}) ▷ (F.value z).obj)) ≫
          F.diagram.presheaf.action x z := (by simpa only [Category.assoc] using hR.symm)
    _ = _ := by simp only [Category.assoc]

private theorem cornerAction_id (F : MarkedSimplicialPresheafDiagram II.{u}) (x : II.{u})
    (hxx : IsTerminal (x ⟶[SSet.{u}] x)) :
    cornerAction F hxx = 𝟙 (F.value x) := by
  apply MarkedSSet.hom_ext
  dsimp only [cornerAction, MarkedSSet.id_hom]
  have heq : hxx.from (𝟙_ SSet.{u}) = eId SSet.{u} x := hxx.hom_ext _ _
  exact (congrArg (fun k ↦ (λ_ (F.value x).obj).inv ≫ (k ▷ (F.value x).obj) ≫
    F.diagram.presheaf.action x x) heq).trans (F.diagram.presheaf.action_id x)

private theorem cornerAction_natural {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y)
    {x y : II.{u}} (hT : IsTerminal (x ⟶[SSet.{u}] y)) :
    cornerAction X hT ≫ MarkedSimplicialPresheafDiagram.component f x =
      MarkedSimplicialPresheafDiagram.component f y ≫ cornerAction Y hT := by
  apply MarkedSSet.hom_ext
  dsimp only [cornerAction, MarkedSSet.comp_hom]
  have hnat : X.diagram.presheaf.action x y ≫ (MarkedSimplicialPresheafDiagram.component f x).hom =
      ((x ⟶[SSet.{u}] y) ◁ (MarkedSimplicialPresheafDiagram.component f y).hom) ≫
        Y.diagram.presheaf.action x y :=
    f.hom.action_naturality x y
  have hpre : ((λ_ (X.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (X.value y).obj)) ≫
      ((x ⟶[SSet.{u}] y) ◁ (MarkedSimplicialPresheafDiagram.component f y).hom) =
      (MarkedSimplicialPresheafDiagram.component f y).hom ≫
        (λ_ (Y.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (Y.value y).obj) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hT.hom_ext _ _
    · simp
  calc _ = (λ_ (X.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (X.value y).obj) ≫
            (X.diagram.presheaf.action x y ≫ (MarkedSimplicialPresheafDiagram.component f x).hom) := by
          simp only [Category.assoc]
    _ = (λ_ (X.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (X.value y).obj) ≫
            (((x ⟶[SSet.{u}] y) ◁ (MarkedSimplicialPresheafDiagram.component f y).hom) ≫
              Y.diagram.presheaf.action x y) :=
          congrArg ((λ_ (X.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (X.value y).obj) ≫ ·) hnat
    _ = (((λ_ (X.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (X.value y).obj)) ≫
            ((x ⟶[SSet.{u}] y) ◁ (MarkedSimplicialPresheafDiagram.component f y).hom)) ≫
            Y.diagram.presheaf.action x y := by simp only [Category.assoc]
    _ = ((MarkedSimplicialPresheafDiagram.component f y).hom ≫
            (λ_ (Y.value y).obj).inv ≫ (hT.from (𝟙_ SSet.{u}) ▷ (Y.value y).obj)) ≫
            Y.diagram.presheaf.action x y := congrArg (· ≫ Y.diagram.presheaf.action x y) hpre
    _ = _ := by simp only [Category.assoc]

/-- The 3-corner skeleton `F_U` of a marked diagram `F` on `I × I`, with `F_U(p00) = F(p01) ⊔_{F(p11)} F(p10)`. -/
def latchingDiag (F : MarkedSimplicialPresheafDiagram II.{u}) :
    MarkedSimplicialPresheafDiagram II.{u} :=
  let a01 := cornerAction F (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let a10 := cornerAction F (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  diagramOnII a01 a10 (pushout.inl a01 a10) (pushout.inr a01 a10) pushout.condition

/-- The latching map `L(F) = F(p01) ⊔_{F(p11)} F(p10) ⟶ F(p00)` in `MarkedSSet`. -/
def latchingComponentMap (F : MarkedSimplicialPresheafDiagram II.{u}) :
    (latchingDiag F).value p00 ⟶ F.value p00 :=
  let a01 := cornerAction F (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let a10 := cornerAction F (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  let b01 := cornerAction F (isTerminal_IProdI_hom p00 p01 (Or.inl rfl) (Or.inr rfl))
  let b10 := cornerAction F (isTerminal_IProdI_hom p00 p10 (Or.inl rfl) (Or.inl rfl))
  let hw : a01 ≫ b01 = a10 ≫ b10 :=
    (cornerAction_comp F _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).trans
      (cornerAction_comp F _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).symm
  eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p00]; rfl) ≫
    pushout.desc b01 b10 hw

private def latchingDiagMap_comp (F : MarkedSimplicialPresheafDiagram II.{u}) (x : II.{u}) :
    (latchingDiag F).value x ⟶ F.value x :=
  match hx : cornerIdx x with
  | (false, false) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, diagramOnII_value, hx, cornerIdx_p00]) ≫
      latchingComponentMap F ≫
      eqToHom (congrArg F.value (by
        rcases II_obj_cases x with rfl | rfl | rfl | rfl
        · rfl
        · simp [cornerIdx_p01] at hx
        · simp [cornerIdx_p10] at hx
        · simp [cornerIdx_p11] at hx))
  | (false, true) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      eqToHom (congrArg F.value (by
        rcases II_obj_cases x with rfl | rfl | rfl | rfl
        · simp [cornerIdx_p00] at hx
        · rfl
        · simp [cornerIdx_p10] at hx
        · simp [cornerIdx_p11] at hx))
  | (true, false) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      eqToHom (congrArg F.value (by
        rcases II_obj_cases x with rfl | rfl | rfl | rfl
        · simp [cornerIdx_p00] at hx
        · simp [cornerIdx_p01] at hx
        · rfl
        · simp [cornerIdx_p11] at hx))
  | (true, true) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      eqToHom (congrArg F.value (by
        rcases II_obj_cases x with rfl | rfl | rfl | rfl
        · simp [cornerIdx_p00] at hx
        · simp [cornerIdx_p01] at hx
        · simp [cornerIdx_p10] at hx
        · rfl))

private theorem diagramOnIIAction_eq {K00 K01 K10 K11 : MarkedSSet.{u}}
    (a01 : K11 ⟶ K01) (a10 : K11 ⟶ K10) (b01 : K01 ⟶ K00) (b10 : K10 ⟶ K00)
    {x y : II.{u}} {cx cy : Bool × Bool} (hx : cornerIdx x = cx) (hy : cornerIdx y = cy) :
    diagramOnIIAction a01 a10 b01 b10 x y =
      ((x ⟶[SSet.{u}] y) ◁ (eqToHom (congrArg (fun c ↦ (cornerVal K00 K01 K10 K11 c).obj) hy))) ≫
        diagramOnIIActionAux a01 a10 b01 b10 x y cx cy hx hy ≫
        eqToHom (congrArg (fun c ↦ (cornerVal K00 K01 K10 K11 c).obj) hx.symm) := by
  subst hx; subst hy; simp [diagramOnIIAction]

private theorem latchingDiagMap_comp_p00 (F : MarkedSimplicialPresheafDiagram II.{u}) :
    latchingDiagMap_comp F p00 = latchingComponentMap F := by
  dsimp only [latchingDiagMap_comp]
  have h : cornerIdx p00.{u} = (false, false) := cornerIdx_p00
  split <;> rename_i heq
  · simp
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq

private theorem latchingDiagMap_comp_p01 (F : MarkedSimplicialPresheafDiagram II.{u}) :
    latchingDiagMap_comp F p01 = eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p01]; rfl) := by
  dsimp only [latchingDiagMap_comp]
  have h : cornerIdx p01.{u} = (false, true) := cornerIdx_p01
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · simp
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq

private theorem latchingDiagMap_comp_p10 (F : MarkedSimplicialPresheafDiagram II.{u}) :
    latchingDiagMap_comp F p10 = eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p10]; rfl) := by
  dsimp only [latchingDiagMap_comp]
  have h : cornerIdx p10.{u} = (true, false) := cornerIdx_p10
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · simp
  · rw [h] at heq; cases heq

private theorem latchingDiagMap_comp_p11 (F : MarkedSimplicialPresheafDiagram II.{u}) :
    latchingDiagMap_comp F p11 = eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p11]; rfl) := by
  dsimp only [latchingDiagMap_comp]
  have h : cornerIdx p11.{u} = (true, true) := cornerIdx_p11
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · simp

private theorem markedSSet_eqToHom_hom {A B : MarkedSSet.{u}} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg MarkedSSet.obj h) := by
  subst h; rfl

private theorem sset_action_diag_eqToHom {W A B C : SSet.{u}}
    (h1 h3 : A = B) (h2 : B = A) (d : B ⟶ C) :
    ((W ◁ eqToHom h1) ≫ snd W B ≫ eqToHom h2) ≫ (eqToHom h3 ≫ d) =
      (W ◁ (eqToHom h3 ≫ d)) ≫ snd W C := by
  subst h1; simp

private theorem sset_action_id_eqToHom {W A B : SSet.{u}} (h1 h3 : A = B) (h2 : B = A) :
    ((W ◁ eqToHom h1) ≫ snd W B ≫ eqToHom h2) ≫ eqToHom h3 =
      (W ◁ eqToHom h3) ≫ snd W B := by
  subst h1; simp

private theorem sset_action_off_eqToHom {W Ax Bx Ay By C : SSet.{u}}
    (hx1 : Bx = Ax) (hx2 : Ax = Bx) (hy1 hy2 : Ay = By) (f : By ⟶ Bx) (g : Bx ⟶ C) :
    ((W ◁ eqToHom hy1) ≫ (snd W By ≫ f) ≫ eqToHom hx1) ≫ (eqToHom hx2 ≫ g) =
      (W ◁ eqToHom hy2) ≫ snd W By ≫ (f ≫ g) := by
  subst hx2; subst hy1; simp

private theorem sset_action_off_id_eqToHom {W Ax Bx Ay By : SSet.{u}}
    (hx1 : Bx = Ax) (hx2 : Ax = Bx) (hy1 hy2 : Ay = By) (f : By ⟶ Bx) :
    ((W ◁ eqToHom hy1) ≫ (snd W By ≫ f) ≫ eqToHom hx1) ≫ eqToHom hx2 =
      (W ◁ eqToHom hy2) ≫ snd W By ≫ f := by
  subst hx2; subst hy1; simp

private theorem sset_action_mor_eqToHom {W Ax Bx Ay By Cx Dx Cy Dy : SSet.{u}}
    (hAx1 : Bx = Ax) (hAx2 : Ax = Bx) (hAy1 hAy2 : Ay = By)
    (hCx1 : Dx = Cx) (hCx2 : Dx = Cx) (hCy1 : Dy = Cy) (hCy2 : Cy = Dy)
    (fX : By ⟶ Bx) (fY : Dy ⟶ Dx) (mX : Bx ⟶ Dx) (mY : By ⟶ Dy)
    (heq : fX ≫ mX = mY ≫ fY) :
    ((W ◁ eqToHom hAy1) ≫ (snd W By ≫ fX) ≫ eqToHom hAx1) ≫
        (eqToHom hAx2 ≫ mX ≫ eqToHom hCx1) =
      (W ◁ (eqToHom hAy2 ≫ mY ≫ eqToHom hCy1)) ≫
        (W ◁ eqToHom hCy2) ≫ (snd W Dy ≫ fY) ≫ eqToHom hCx2 := by
  subst hAx2; subst hAy1; subst hCx1; subst hCy2
  simp [Category.assoc, heq]

private theorem sset_action_mor_id_eqToHom {W A B C D : SSet.{u}}
    (hA1 hA3 : A = B) (hA2 : B = A) (hC1 hC3 : D = C) (hC2 : C = D) (m : B ⟶ D) :
    ((W ◁ eqToHom hA1) ≫ snd W B ≫ eqToHom hA2) ≫
        (eqToHom hA3 ≫ m ≫ eqToHom hC1) =
      (W ◁ (eqToHom hA3 ≫ m ≫ eqToHom hC1)) ≫
        (W ◁ eqToHom hC2) ≫ snd W D ≫ eqToHom hC3 := by
  subst hA1; subst hC2
  simp

private theorem pushout_inl_map {C : Type*} [Category C] {W X Y W' X' Y' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {f' : W' ⟶ X'} {g' : W' ⟶ Y'}
    [HasPushout f g] [HasPushout f' g']
    (b : X ⟶ X') (c : Y ⟶ Y') (a : W ⟶ W')
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ c = a ≫ g') :
    pushout.inl f g ≫ pushout.map f g f' g' b c a h₁ h₂ = b ≫ pushout.inl f' g' := by
  simp [pushout.map]

private theorem pushout_inr_map {C : Type*} [Category C] {W X Y W' X' Y' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {f' : W' ⟶ X'} {g' : W' ⟶ Y'}
    [HasPushout f g] [HasPushout f' g']
    (b : X ⟶ X') (c : Y ⟶ Y') (a : W ⟶ W')
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ c = a ≫ g') :
    pushout.inr f g ≫ pushout.map f g f' g' b c a h₁ h₂ = c ≫ pushout.inr f' g' := by
  simp [pushout.map]

set_option backward.isDefEq.respectTransparency false in
private theorem latchingDiagMap_action (F : MarkedSimplicialPresheafDiagram II.{u}) (x y : II.{u}) :
    (latchingDiag F).diagram.presheaf.action x y ≫ (latchingDiagMap_comp F x).hom =
      ((x ⟶[SSet.{u}] y) ◁ (latchingDiagMap_comp F y).hom) ≫ F.diagram.presheaf.action x y := by
  have hact (u v : II.{u}) (hT : IsTerminal (u ⟶[SSet.{u}] v)) :
      snd (u ⟶[SSet.{u}] v) (F.value v).obj ≫ (cornerAction F hT).hom =
        F.diagram.presheaf.action u v := by
    dsimp only [cornerAction]
    have h1 : snd (u ⟶[SSet.{u}] v) (F.value v).obj ≫ (λ_ (F.value v).obj).inv ≫
        (hT.from (𝟙_ SSet.{u}) ▷ (F.value v).obj) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hT.hom_ext _ _
      · simp
    calc _ = (snd (u ⟶[SSet.{u}] v) (F.value v).obj ≫ (λ_ (F.value v).obj).inv ≫
            (hT.from (𝟙_ SSet.{u}) ▷ (F.value v).obj)) ≫ F.diagram.presheaf.action u v := by
          simp only [Category.assoc]
      _ = _ := (congrArg (· ≫ F.diagram.presheaf.action u v) h1).trans (Category.id_comp _)
  let a01 := cornerAction F (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let a10 := cornerAction F (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  let inl := pushout.inl a01 a10
  let inr := pushout.inr a01 a10
  have hstep := diagramOnIIPresheaf_action a01 a10 inl inr pushout.condition x y
  refine (congrArg (· ≫ (latchingDiagMap_comp F x).hom) hstep).trans ?_
  rcases II_obj_cases x with rfl | rfl | rfl | rfl <;>
    rcases II_obj_cases y with rfl | rfl | rfl | rfl
  · -- (p00, p00)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p00) (y := p00) cornerIdx_p00 cornerIdx_p00
    have h1 := hact p00 p00 (isTerminal_IProdI_hom p00 p00 (Or.inl rfl) (Or.inl rfl))
    rw [cornerAction_id, MarkedSSet.id_hom, Category.comp_id] at h1
    rw [latchingDiagMap_comp_p00, ha]; dsimp only [diagramOnIIActionAux, latchingComponentMap]
    rw [MarkedSSet.comp_hom, markedSSet_eqToHom_hom, ← h1]
    exact sset_action_diag_eqToHom _ _ _ _
  · -- (p00, p01)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p00) (y := p01) cornerIdx_p00 cornerIdx_p01
    rw [latchingDiagMap_comp_p00, latchingDiagMap_comp_p01, ha]
    dsimp only [diagramOnIIActionAux, latchingComponentMap]
    rw [MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom,
      sset_action_off_eqToHom, ← MarkedSSet.comp_hom, pushout.inl_desc]
    exact congrArg (_ ≫ ·) (hact p00 p01 _)
  · -- (p00, p10)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p00) (y := p10) cornerIdx_p00 cornerIdx_p10
    rw [latchingDiagMap_comp_p00, latchingDiagMap_comp_p10, ha]
    dsimp only [diagramOnIIActionAux, latchingComponentMap]
    rw [MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom,
      sset_action_off_eqToHom, ← MarkedSSet.comp_hom, pushout.inr_desc]
    exact congrArg (_ ≫ ·) (hact p00 p10 _)
  · -- (p00, p11)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p00) (y := p11) cornerIdx_p00 cornerIdx_p11
    rw [latchingDiagMap_comp_p00, latchingDiagMap_comp_p11, ha]
    dsimp only [diagramOnIIActionAux, latchingComponentMap]
    have hm : (a01.hom ≫ inl.hom) ≫
        (pushout.desc (cornerAction F (isTerminal_IProdI_hom p00 p01 (Or.inl rfl) (Or.inr rfl)))
          (cornerAction F (isTerminal_IProdI_hom p00 p10 (Or.inl rfl) (Or.inl rfl)))
          ((cornerAction_comp F _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).trans
            (cornerAction_comp F _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).symm)).hom =
        (cornerAction F (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).hom := by
      rw [← MarkedSSet.comp_hom, ← MarkedSSet.comp_hom, Category.assoc, pushout.inl_desc,
        cornerAction_comp]
    rw [MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom,
      sset_action_off_eqToHom, hm]
    exact congrArg (_ ≫ ·) (hact p00 p11 _)
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p01, p01)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p01) (y := p01) cornerIdx_p01 cornerIdx_p01
    have h1 := hact p01 p01 (isTerminal_IProdI_hom p01 p01 (Or.inl rfl) (Or.inr rfl))
    rw [cornerAction_id, MarkedSSet.id_hom, Category.comp_id] at h1
    rw [latchingDiagMap_comp_p01, ha]; dsimp only [diagramOnIIActionAux]
    rw [markedSSet_eqToHom_hom]
    exact (sset_action_id_eqToHom _ _ _).trans (congrArg (_ ≫ ·) h1)
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p01, p11)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p01) (y := p11) cornerIdx_p01 cornerIdx_p11
    rw [latchingDiagMap_comp_p01, latchingDiagMap_comp_p11, ha]; dsimp only [diagramOnIIActionAux]
    rw [markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, sset_action_off_id_eqToHom]
    exact congrArg (_ ≫ ·) (hact p01 p11 _)
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · -- (p10, p10)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p10) (y := p10) cornerIdx_p10 cornerIdx_p10
    have h1 := hact p10 p10 (isTerminal_IProdI_hom p10 p10 (Or.inr rfl) (Or.inl rfl))
    rw [cornerAction_id, MarkedSSet.id_hom, Category.comp_id] at h1
    rw [latchingDiagMap_comp_p10, ha]; dsimp only [diagramOnIIActionAux]
    rw [markedSSet_eqToHom_hom]
    exact (sset_action_id_eqToHom _ _ _).trans (congrArg (_ ≫ ·) h1)
  · -- (p10, p11)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p10) (y := p11) cornerIdx_p10 cornerIdx_p11
    rw [latchingDiagMap_comp_p10, latchingDiagMap_comp_p11, ha]; dsimp only [diagramOnIIActionAux]
    rw [markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, sset_action_off_id_eqToHom]
    exact congrArg (_ ≫ ·) (hact p10 p11 _)
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p11, p11)
    have ha := diagramOnIIAction_eq a01 a10 inl inr (x := p11) (y := p11) cornerIdx_p11 cornerIdx_p11
    have h1 := hact p11 p11 (isTerminal_IProdI_hom p11 p11 (Or.inr rfl) (Or.inr rfl))
    rw [cornerAction_id, MarkedSSet.id_hom, Category.comp_id] at h1
    rw [latchingDiagMap_comp_p11, ha]; dsimp only [diagramOnIIActionAux]
    rw [markedSSet_eqToHom_hom]
    exact (sset_action_id_eqToHom _ _ _).trans (congrArg (_ ≫ ·) h1)

/-- The canonical map `F_U ⟶ F` on `I × I`. -/
def latchingDiagMap (F : MarkedSimplicialPresheafDiagram II.{u}) :
    latchingDiag F ⟶ F :=
  ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ (latchingDiagMap_comp F x).hom)
      (latchingDiagMap_action F),
    fun x _ he ↦ (latchingDiagMap_comp F x).map_mem he⟩

private theorem latchingDiagMap_component_p00 (F : MarkedSimplicialPresheafDiagram II.{u}) :
    MarkedSimplicialPresheafDiagram.component (latchingDiagMap F) p00 =
      latchingComponentMap F := by
  apply MarkedSSet.hom_ext
  exact congrArg MarkedSSet.Hom.hom (latchingDiagMap_comp_p00 F)

/-- Every diagram `F` on `I × I` is a pushout of `latchingDiag F` and `free (v₀, v₀) (F(v₀, v₀))`
along `free (v₀, v₀) ((latchingDiag F)(v₀, v₀))`. -/
theorem isPushout_latchingDiag (F : MarkedSimplicialPresheafDiagram II.{u}) :
    let jU : (freeMarkedDiagramFunctor p00).obj ((latchingDiag F).value p00) ⟶
        latchingDiag F :=
      ((freeMarkedDiagramAdjunction p00).homEquiv _ _).symm (𝟙 _)
    let i00 : (freeMarkedDiagramFunctor p00).obj (F.value p00) ⟶ F :=
      ((freeMarkedDiagramAdjunction p00).homEquiv _ _).symm (𝟙 _)
    IsPushout jU
      ((freeMarkedDiagramFunctor p00).map (latchingComponentMap F))
      (latchingDiagMap F) i00 := by
  intro jU i00
  have hw : jU ≫ latchingDiagMap F =
      (freeMarkedDiagramFunctor p00).map (latchingComponentMap F) ≫ i00 := by
    apply ((freeMarkedDiagramAdjunction p00).homEquiv _ F).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
    dsimp only [jU, i00]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp, Category.comp_id]
    exact latchingDiagMap_component_p00 F
  refine IsPushout.of_isColimit (MarkedSimplicialPresheafDiagram.isColimitOfEval
    (c := PushoutCocone.mk (latchingDiagMap F) i00 hw) (fun x ↦ ?_))
  have hsq (z : II.{u}) : CommSq
      ((MarkedSimplicialPresheafDiagram.evaluateAt z).map jU)
      ((MarkedSimplicialPresheafDiagram.evaluateAt z).map
        ((freeMarkedDiagramFunctor p00).map (latchingComponentMap F)))
      ((MarkedSimplicialPresheafDiagram.evaluateAt z).map (latchingDiagMap F))
      ((MarkedSimplicialPresheafDiagram.evaluateAt z).map i00) :=
    ⟨(MarkedSimplicialPresheafDiagram.component_comp _ _ _).symm.trans
      ((congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k z) hw).trans
        (MarkedSimplicialPresheafDiagram.component_comp _ _ _))⟩
  rcases II_obj_psum x with rfl | rfl | rfl | rfl
  · have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p00).map jU) :=
      isIso_freeCounit_eval p00 (isTerminal_IProdI_hom p00 p00 (Or.inl rfl) (Or.inl rfl))
        (latchingDiag F)
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p00).map i00) :=
      isIso_freeCounit_eval p00 (isTerminal_IProdI_hom p00 p00 (Or.inl rfl) (Or.inl rfl)) F
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt p00) hw
      (IsPushout.of_horiz_isIso (hsq p00))
  · have hInit1 := isInitial_free_eval (isInitial_IProdI_hom_snd (x := p01) (y := p00) rfl rfl)
      ((latchingDiag F).value p00)
    have hInit2 := isInitial_free_eval (isInitial_IProdI_hom_snd (x := p01) (y := p00) rfl rfl)
      (F.value p00)
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p01).map
        ((freeMarkedDiagramFunctor p00).map (latchingComponentMap F))) :=
      ⟨⟨hInit2.to _, hInit1.hom_ext _ _, hInit2.hom_ext _ _⟩⟩
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p01).map (latchingDiagMap F)) := by
      have heq : (MarkedSimplicialPresheafDiagram.evaluateAt p01).map (latchingDiagMap F) =
          latchingDiagMap_comp F p01 := MarkedSSet.hom_ext rfl
      rw [heq, latchingDiagMap_comp_p01]; infer_instance
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt p01) hw
      (IsPushout.of_vert_isIso (hsq p01))
  · have hInit1 := isInitial_free_eval (isInitial_IProdI_hom_fst (x := p10) (y := p00) rfl rfl)
      ((latchingDiag F).value p00)
    have hInit2 := isInitial_free_eval (isInitial_IProdI_hom_fst (x := p10) (y := p00) rfl rfl)
      (F.value p00)
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p10).map
        ((freeMarkedDiagramFunctor p00).map (latchingComponentMap F))) :=
      ⟨⟨hInit2.to _, hInit1.hom_ext _ _, hInit2.hom_ext _ _⟩⟩
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p10).map (latchingDiagMap F)) := by
      have heq : (MarkedSimplicialPresheafDiagram.evaluateAt p10).map (latchingDiagMap F) =
          latchingDiagMap_comp F p10 := MarkedSSet.hom_ext rfl
      rw [heq, latchingDiagMap_comp_p10]; infer_instance
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt p10) hw
      (IsPushout.of_vert_isIso (hsq p10))
  · have hInit1 := isInitial_free_eval (isInitial_IProdI_hom_fst (x := p11) (y := p00) rfl rfl)
      ((latchingDiag F).value p00)
    have hInit2 := isInitial_free_eval (isInitial_IProdI_hom_fst (x := p11) (y := p00) rfl rfl)
      (F.value p00)
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p11).map
        ((freeMarkedDiagramFunctor p00).map (latchingComponentMap F))) :=
      ⟨⟨hInit2.to _, hInit1.hom_ext _ _, hInit2.hom_ext _ _⟩⟩
    have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt p11).map (latchingDiagMap F)) := by
      have heq : (MarkedSimplicialPresheafDiagram.evaluateAt p11).map (latchingDiagMap F) =
          latchingDiagMap_comp F p11 := MarkedSSet.hom_ext rfl
      rw [heq, latchingDiagMap_comp_p11]; infer_instance
    exact isColimit_mapCocone_of_isPushout (MarkedSimplicialPresheafDiagram.evaluateAt p11) hw
      (IsPushout.of_vert_isIso (hsq p11))

/-- Componentwise map `latchingDiag X ⟶ latchingDiag Y` induced by `f : X ⟶ Y`. -/
private def latchingDiagMapMor_comp {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y)
    (x : II.{u}) : (latchingDiag X).value x ⟶ (latchingDiag Y).value x :=
  match hx : cornerIdx x with
  | (false, false) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      pushout.map _ _ _ _
        (MarkedSimplicialPresheafDiagram.component f p01)
        (MarkedSimplicialPresheafDiagram.component f p10)
        (MarkedSimplicialPresheafDiagram.component f p11)
        (cornerAction_natural f _) (cornerAction_natural f _) ≫
      eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl)
  | (false, true) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      MarkedSimplicialPresheafDiagram.component f p01 ≫
      eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl)
  | (true, false) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      MarkedSimplicialPresheafDiagram.component f p10 ≫
      eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl)
  | (true, true) =>
    eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl) ≫
      MarkedSimplicialPresheafDiagram.component f p11 ≫
      eqToHom (by rw [latchingDiag, diagramOnII_value, hx]; rfl)

private theorem latchingDiagMapMor_comp_p00 {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiagMapMor_comp f p00 =
      eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p00]; rfl) ≫
        pushout.map _ _ _ _
          (MarkedSimplicialPresheafDiagram.component f p01)
          (MarkedSimplicialPresheafDiagram.component f p10)
          (MarkedSimplicialPresheafDiagram.component f p11)
          (cornerAction_natural f _) (cornerAction_natural f _) ≫
        eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p00]; rfl) := by
  dsimp only [latchingDiagMapMor_comp]
  have h : cornerIdx p00.{u} = (false, false) := cornerIdx_p00
  split <;> rename_i heq
  · rfl
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq

private theorem latchingDiagMapMor_comp_p01 {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiagMapMor_comp f p01 =
      eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p01]; rfl) ≫
        MarkedSimplicialPresheafDiagram.component f p01 ≫
        eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p01]; rfl) := by
  dsimp only [latchingDiagMapMor_comp]
  have h : cornerIdx p01.{u} = (false, true) := cornerIdx_p01
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rfl
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq

private theorem latchingDiagMapMor_comp_p10 {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiagMapMor_comp f p10 =
      eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p10]; rfl) ≫
        MarkedSimplicialPresheafDiagram.component f p10 ≫
        eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p10]; rfl) := by
  dsimp only [latchingDiagMapMor_comp]
  have h : cornerIdx p10.{u} = (true, false) := cornerIdx_p10
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rfl
  · rw [h] at heq; cases heq

private theorem latchingDiagMapMor_comp_p11 {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiagMapMor_comp f p11 =
      eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p11]; rfl) ≫
        MarkedSimplicialPresheafDiagram.component f p11 ≫
        eqToHom (by rw [latchingDiag, diagramOnII_value, cornerIdx_p11]; rfl) := by
  dsimp only [latchingDiagMapMor_comp]
  have h : cornerIdx p11.{u} = (true, true) := cornerIdx_p11
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq
  · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem latchingDiagMapMor_action {X Y : MarkedSimplicialPresheafDiagram II.{u}}
    (f : X ⟶ Y) (x y : II.{u}) :
    (latchingDiag X).diagram.presheaf.action x y ≫ (latchingDiagMapMor_comp f x).hom =
      ((x ⟶[SSet.{u}] y) ◁ (latchingDiagMapMor_comp f y).hom) ≫
        (latchingDiag Y).diagram.presheaf.action x y := by
  let aX01 := cornerAction X (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let aX10 := cornerAction X (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  let aY01 := cornerAction Y (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let aY10 := cornerAction Y (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  have hX := diagramOnIIPresheaf_action aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10) pushout.condition x y
  have hY := diagramOnIIPresheaf_action aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10) pushout.condition x y
  refine (congrArg (· ≫ (latchingDiagMapMor_comp f x).hom) hX).trans ?_
  refine Eq.trans ?_ (congrArg (((x ⟶[SSet.{u}] y) ◁ (latchingDiagMapMor_comp f y).hom) ≫ ·) hY.symm)
  have hsnd' {A U V V' W : SSet.{u}} (g₁ : U ⟶ V) (g₂ : V ⟶ W) (h₁ : U ⟶ V') (h₂ : V' ⟶ W)
      (heq : g₁ ≫ g₂ = h₁ ≫ h₂) :
      (snd A U ≫ g₁) ≫ g₂ = (A ◁ h₁) ≫ snd A V' ≫ h₂ := by
    simp only [Category.assoc, whiskerLeft_snd_assoc, heq]
  have hsnd_id {A U V : SSet.{u}} (g : U ⟶ V) :
      snd A U ≫ g = (A ◁ g) ≫ snd A V := by simp
  rcases II_obj_cases x with rfl | rfl | rfl | rfl <;>
    rcases II_obj_cases y with rfl | rfl | rfl | rfl
  · -- (p00, p00)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p00) (y := p00) cornerIdx_p00 cornerIdx_p00
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p00) (y := p00) cornerIdx_p00 cornerIdx_p00
    rw [hax, hay, latchingDiagMapMor_comp_p00]; dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_id_eqToHom _ _ _ _ _ _ _
  · -- (p00, p01)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p00) (y := p01) cornerIdx_p00 cornerIdx_p01
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p00) (y := p01) cornerIdx_p00 cornerIdx_p01
    rw [hax, hay, latchingDiagMapMor_comp_p00, latchingDiagMapMor_comp_p01]
    dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
      markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_eqToHom _ _ _ _ _ _ _ _ _ _ _ _
      (congrArg MarkedSSet.Hom.hom (pushout_inl_map
        (MarkedSimplicialPresheafDiagram.component f p01)
        (MarkedSimplicialPresheafDiagram.component f p10)
        (MarkedSimplicialPresheafDiagram.component f p11)
        (cornerAction_natural f _) (cornerAction_natural f _)))
  · -- (p00, p10)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p00) (y := p10) cornerIdx_p00 cornerIdx_p10
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p00) (y := p10) cornerIdx_p00 cornerIdx_p10
    rw [hax, hay, latchingDiagMapMor_comp_p00, latchingDiagMapMor_comp_p10]
    dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
      markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_eqToHom _ _ _ _ _ _ _ _ _ _ _ _
      (congrArg MarkedSSet.Hom.hom (pushout_inr_map
        (MarkedSimplicialPresheafDiagram.component f p01)
        (MarkedSimplicialPresheafDiagram.component f p10)
        (MarkedSimplicialPresheafDiagram.component f p11)
        (cornerAction_natural f _) (cornerAction_natural f _)))
  · -- (p00, p11)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p00) (y := p11) cornerIdx_p00 cornerIdx_p11
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p00) (y := p11) cornerIdx_p00 cornerIdx_p11
    rw [hax, hay, latchingDiagMapMor_comp_p00, latchingDiagMapMor_comp_p11]
    dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
      markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    have hm : (aX01 ≫ pushout.inl aX01 aX10).hom ≫
        (pushout.map aX01 aX10 aY01 aY10
          (MarkedSimplicialPresheafDiagram.component f p01)
          (MarkedSimplicialPresheafDiagram.component f p10)
          (MarkedSimplicialPresheafDiagram.component f p11)
          (cornerAction_natural f _) (cornerAction_natural f _)).hom =
        (MarkedSimplicialPresheafDiagram.component f p11).hom ≫
          (aY01 ≫ pushout.inl aY01 aY10).hom := by
      rw [← MarkedSSet.comp_hom, ← MarkedSSet.comp_hom, Category.assoc, pushout_inl_map,
        ← Category.assoc, cornerAction_natural f _, Category.assoc]
    exact sset_action_mor_eqToHom _ _ _ _ _ _ _ _ _ _ _ _ hm
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p01, p01)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p01) (y := p01) cornerIdx_p01 cornerIdx_p01
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p01) (y := p01) cornerIdx_p01 cornerIdx_p01
    rw [hax, hay, latchingDiagMapMor_comp_p01]; dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_id_eqToHom _ _ _ _ _ _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p01, p11)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p01) (y := p11) cornerIdx_p01 cornerIdx_p11
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p01) (y := p11) cornerIdx_p01 cornerIdx_p11
    rw [hax, hay, latchingDiagMapMor_comp_p01, latchingDiagMapMor_comp_p11]
    dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
      markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_eqToHom _ _ _ _ _ _ _ _ _ _ _ _
      (congrArg MarkedSSet.Hom.hom (cornerAction_natural f _))
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · -- (p10, p10)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p10) (y := p10) cornerIdx_p10 cornerIdx_p10
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p10) (y := p10) cornerIdx_p10 cornerIdx_p10
    rw [hax, hay, latchingDiagMapMor_comp_p10]; dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_id_eqToHom _ _ _ _ _ _ _
  · -- (p10, p11)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p10) (y := p11) cornerIdx_p10 cornerIdx_p11
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p10) (y := p11) cornerIdx_p10 cornerIdx_p11
    rw [hax, hay, latchingDiagMapMor_comp_p10, latchingDiagMapMor_comp_p11]
    dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
      markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_eqToHom _ _ _ _ _ _ _ _ _ _ _ _
      (congrArg MarkedSSet.Hom.hom (cornerAction_natural f _))
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_fst rfl rfl)).hom_ext _ _
  · exact (isInitial_tensor_left (isInitial_IProdI_hom_snd rfl rfl)).hom_ext _ _
  · -- (p11, p11)
    have hax := diagramOnIIAction_eq aX01 aX10 (pushout.inl aX01 aX10) (pushout.inr aX01 aX10)
      (x := p11) (y := p11) cornerIdx_p11 cornerIdx_p11
    have hay := diagramOnIIAction_eq aY01 aY10 (pushout.inl aY01 aY10) (pushout.inr aY01 aY10)
      (x := p11) (y := p11) cornerIdx_p11 cornerIdx_p11
    rw [hax, hay, latchingDiagMapMor_comp_p11]; dsimp only [diagramOnIIActionAux]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
    exact sset_action_mor_id_eqToHom _ _ _ _ _ _ _

private def latchingDiagMapMor {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiag X ⟶ latchingDiag Y :=
  ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ (latchingDiagMapMor_comp f x).hom)
      (latchingDiagMapMor_action f),
    fun x _ he ↦ (latchingDiagMapMor_comp f x).map_mem he⟩

private theorem latchingDiagMapMor_comm {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y) :
    latchingDiagMapMor f ≫ latchingDiagMap Y = latchingDiagMap X ≫ f := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change (latchingDiagMapMor_comp f x ≫ latchingDiagMap_comp Y x).hom =
    (latchingDiagMap_comp X x ≫ MarkedSimplicialPresheafDiagram.component f x).hom
  congr 1
  rcases II_obj_cases x with rfl | rfl | rfl | rfl
  · rw [latchingDiagMapMor_comp_p00, latchingDiagMap_comp_p00, latchingDiagMap_comp_p00]
    dsimp only [latchingComponentMap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout_inl_map, Category.assoc, pushout.inl_desc, pushout.inl_desc_assoc]
      exact (cornerAction_natural f _).symm
    · rw [← Category.assoc, pushout_inr_map, Category.assoc, pushout.inr_desc, pushout.inr_desc_assoc]
      exact (cornerAction_natural f _).symm
  · rw [latchingDiagMapMor_comp_p01, latchingDiagMap_comp_p01, latchingDiagMap_comp_p01]
    simp
  · rw [latchingDiagMapMor_comp_p10, latchingDiagMap_comp_p10, latchingDiagMap_comp_p10]
    simp
  · rw [latchingDiagMapMor_comp_p11, latchingDiagMap_comp_p11, latchingDiagMap_comp_p11]
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_latchingDiagMapMor {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y)
    (h11 : IsIso (MarkedSimplicialPresheafDiagram.component f p11))
    (h01 : IsIso (MarkedSimplicialPresheafDiagram.component f p01))
    (h10 : IsIso (MarkedSimplicialPresheafDiagram.component f p10)) :
    IsIso (latchingDiagMapMor f) := by
  have hcomp (x : II.{u}) : IsIso (latchingDiagMapMor_comp f x) := by
    rcases II_obj_cases x with rfl | rfl | rfl | rfl
    · rw [latchingDiagMapMor_comp_p00]; infer_instance
    · rw [latchingDiagMapMor_comp_p01]; infer_instance
    · rw [latchingDiagMapMor_comp_p10]; infer_instance
    · rw [latchingDiagMapMor_comp_p11]; infer_instance
  let invComp (x : II.{u}) : (latchingDiag Y).value x ⟶ (latchingDiag X).value x :=
    haveI := hcomp x; inv (latchingDiagMapMor_comp f x)
  have hInvAct (x y : II.{u}) :
      (latchingDiag Y).diagram.presheaf.action x y ≫ (invComp x).hom =
        ((x ⟶[SSet.{u}] y) ◁ (invComp y).hom) ≫ (latchingDiag X).diagram.presheaf.action x y := by
    have := hcomp x; have := hcomp y
    have hIsoX : IsIso (latchingDiagMapMor_comp f x).hom :=
      MarkedSSet.forget.map_isIso (latchingDiagMapMor_comp f x)
    apply (cancel_mono (latchingDiagMapMor_comp f x).hom).1
    have h1 : (invComp x).hom ≫ (latchingDiagMapMor_comp f x).hom = 𝟙 _ :=
      congrArg MarkedSSet.Hom.hom (IsIso.inv_hom_id (latchingDiagMapMor_comp f x))
    have h2 : (invComp y).hom ≫ (latchingDiagMapMor_comp f y).hom = 𝟙 _ :=
      congrArg MarkedSSet.Hom.hom (IsIso.inv_hom_id (latchingDiagMapMor_comp f y))
    rw [Category.assoc, h1, Category.assoc, latchingDiagMapMor_action f x y, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, h2, whiskerLeft_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let invMor : latchingDiag Y ⟶ latchingDiag X :=
    ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ (invComp x).hom) hInvAct,
      fun x _ he ↦ (invComp x).map_mem he⟩
  refine ⟨⟨invMor, ?_, ?_⟩⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    have := hcomp x
    exact congrArg MarkedSSet.Hom.hom (IsIso.hom_inv_id (latchingDiagMapMor_comp f x))
  · apply MarkedSimplicialPresheafDiagram.Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    have := hcomp x
    exact congrArg MarkedSSet.Hom.hom (IsIso.inv_hom_id (latchingDiagMapMor_comp f x))

private theorem mono_tensorHom_sset {A₁ A₂ B₁ B₂ : SSet.{u}}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) [Mono f] [Mono g] : Mono (f ⊗ₘ g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hf : Function.Injective (f.app d) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
  have hg : Function.Injective (g.app d) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance d)
  exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))

private theorem free_map_component_eqToHom {C : SmallSimplicialCategory.{u}} (x y : C)
    {K L : MarkedSSet.{u}} (k : K ⟶ L) :
    (MarkedSimplicialPresheafDiagram.evaluateAt y).map ((freeMarkedDiagramFunctor x).map k) ≫
      eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value x L y) =
    eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value x K y) ≫
      (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] x) ◁ k) := by
  change MarkedSimplicialPresheafDiagram.component ((freeMarkedDiagramFunctor x).map k) y ≫
    eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value x L y) = _
  rw [MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_map_component, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **Key left Kan extension reduction on `I × I`**: if `f : X ⟶ Y` is an isomorphism at
`(v₁, v₁)`, `(v₀, v₁)`, and `(v₁, v₀)`, the target latching map `Y_U(v₀, v₀) ⟶ Y(v₀, v₀)` is
a cofibration (`Mono`), and `f(v₀, v₀)` is an `absoluteCartesianEquivalences`, then for EVERY
`ψ : I × I ⟶ D` and EVERY `d : D`, `((extend ψ).map f)(d)` is an `absoluteCartesianEquivalences`! -/
theorem absoluteCartesianEquivalences_extend_of_IProdI
    {D : SmallSimplicialCategory.{u}} (ψ : II.{u} ⟶ D)
    {X Y : MarkedSimplicialPresheafDiagram II.{u}} (f : X ⟶ Y)
    (h11 : IsIso (MarkedSimplicialPresheafDiagram.component f p11))
    (h01 : IsIso (MarkedSimplicialPresheafDiagram.component f p01))
    (h10 : IsIso (MarkedSimplicialPresheafDiagram.component f p10))
    (hCofY : MarkedSSet.cofibrations (latchingComponentMap Y))
    (h00 : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component f p00))
    (d : D) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend ψ).map f) d) := by
  have : IsIso (latchingDiagMapMor f) := isIso_latchingDiagMapMor f h11 h01 h10
  have : IsIso (MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00) :=
    (MarkedSimplicialPresheafDiagram.evaluateAt p00).map_isIso (latchingDiagMapMor f)
  have hnat_comp : latchingComponentMap X ≫ MarkedSimplicialPresheafDiagram.component f p00 =
      MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00 ≫
        latchingComponentMap Y := by
    rw [← latchingDiagMap_component_p00 X, ← latchingDiagMap_component_p00 Y]
    change MarkedSimplicialPresheafDiagram.component (latchingDiagMap X ≫ f) p00 =
      MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f ≫ latchingDiagMap Y) p00
    rw [latchingDiagMapMor_comm]
  have hCofX : MarkedSSet.cofibrations (latchingComponentMap X) := by
    rw [MarkedSSet.cofibrations_iff] at hCofY ⊢
    have hfac : (latchingComponentMap X).hom ≫
        (MarkedSimplicialPresheafDiagram.component f p00).hom =
        (MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00).hom ≫
          (latchingComponentMap Y).hom :=
      congrArg MarkedSSet.Hom.hom hnat_comp
    have : Mono ((MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00).hom ≫
        (latchingComponentMap Y).hom) := by
      have : IsIso (MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00).hom :=
        MarkedSSet.forget.map_isIso
          (MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00)
      exact mono_comp _ _
    exact mono_of_mono_fac hfac
  let G : MarkedSimplicialPresheafDiagram II.{u} ⥤ MarkedSSet.{u} :=
    MarkedSimplicialPresheafDiagram.extend ψ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt d
  have : PreservesColimitsOfSize.{u, u} (MarkedSimplicialPresheafDiagram.extend ψ) :=
    (MarkedSimplicialPresheafDiagram.extendAdjunction ψ).leftAdjoint_preservesColimits
  have hpoX := (isPushout_latchingDiag X).map G
  have hpoY := (isPushout_latchingDiag Y).map G
  let eFree (K : MarkedSSet.{u}) :
      G.obj ((freeMarkedDiagramFunctor p00).obj K) ≅
        MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ⊗ K :=
    (MarkedSimplicialPresheafDiagram.evaluateAt d).mapIso
      ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).app K) ≪≫
    eqToIso (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value (ψ.obj p00) K d)
  have hFreeNat {K L : MarkedSSet.{u}} (k : K ⟶ L) :
      G.map ((freeMarkedDiagramFunctor p00).map k) ≫ (eFree L).hom =
        (eFree K).hom ≫ (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ◁ k) := by
    have hnat : G.map ((freeMarkedDiagramFunctor p00).map k) ≫
        (MarkedSimplicialPresheafDiagram.evaluateAt d).map
          ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app L) =
        (MarkedSimplicialPresheafDiagram.evaluateAt d).map
          ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app K) ≫
        (MarkedSimplicialPresheafDiagram.evaluateAt d).map
          ((freeMarkedDiagramFunctor (ψ.obj p00)).map k) := by
      have h := congrArg (MarkedSimplicialPresheafDiagram.evaluateAt d).map
        ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.naturality k)
      simp only [Functor.map_comp] at h
      exact h
    have hfree := free_map_component_eqToHom (ψ.obj p00) d k
    calc G.map ((freeMarkedDiagramFunctor p00).map k) ≫ (eFree L).hom
        = (G.map ((freeMarkedDiagramFunctor p00).map k) ≫
            (MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app L)) ≫
            eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value (ψ.obj p00) L d) :=
          (Category.assoc _ _ _).symm
      _ = ((MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app K) ≫
            (MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((freeMarkedDiagramFunctor (ψ.obj p00)).map k)) ≫
            eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value (ψ.obj p00) L d) :=
          congrArg (· ≫ _) hnat
      _ = (MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app K) ≫
            ((MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((freeMarkedDiagramFunctor (ψ.obj p00)).map k) ≫
              eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value (ψ.obj p00) L d)) :=
          Category.assoc _ _ _
      _ = (MarkedSimplicialPresheafDiagram.evaluateAt d).map
              ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ p00).hom.app K) ≫
            (eqToHom (MarkedSimplicialPresheafDiagram.freeMarkedDiagramFunctor_obj_value (ψ.obj p00) K d) ≫
              (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ◁ k)) :=
          congrArg (_ ≫ ·) hfree
      _ = (eFree K).hom ≫ (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ◁ k) :=
          (Category.assoc _ _ _).symm
  have hFreeCof {K L : MarkedSSet.{u}} (k : K ⟶ L) (hk : MarkedSSet.cofibrations k) :
      MarkedSSet.cofibrations (G.map ((freeMarkedDiagramFunctor p00).map k)) := by
    rw [MarkedSSet.cofibrations_iff] at hk ⊢
    have heq : G.map ((freeMarkedDiagramFunctor p00).map k) =
        (eFree K).hom ≫ (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ◁ k) ≫ (eFree L).inv := by
      have h := congrArg (· ≫ (eFree L).inv) (hFreeNat k)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    have heq_hom := congrArg MarkedSSet.Hom.hom heq
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom,
      ← MonoidalCategory.id_tensorHom] at heq_hom
    rw [heq_hom]
    have : IsIso (eFree K).hom.hom := MarkedSSet.forget.map_isIso (eFree K).hom
    have : IsIso (eFree L).inv.hom := MarkedSSet.forget.map_isIso (eFree L).inv
    have : Mono (𝟙 (d ⟶[SSet.{u}] ψ.obj p00) ⊗ₘ k.hom) :=
      mono_tensorHom_sset (𝟙 _) k.hom
    exact mono_comp _ _
  have hFreeEquiv {K L : MarkedSSet.{u}} (k : K ⟶ L)
      (hk : MarkedSSet.absoluteCartesianEquivalences k) :
      MarkedSSet.absoluteCartesianEquivalences
        (G.map ((freeMarkedDiagramFunctor p00).map k)) := by
    have heq : G.map ((freeMarkedDiagramFunctor p00).map k) =
        (eFree K).hom ≫ (MarkedSSet.sharp.obj (d ⟶[SSet.{u}] ψ.obj p00) ◁ k) ≫ (eFree L).inv := by
      have h := congrArg (· ≫ (eFree L).inv) (hFreeNat k)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    rw [heq]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
      (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
        (MarkedSSet.absoluteCartesianEquivalences_whiskerLeft _ hk)
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _))
  -- Apply pushout cube to the flipped squares (with vertical cofibrations on top)!
  refine MarkedSSet.absoluteCartesianEquivalences_of_isPushout_cube hpoX.flip hpoY.flip
    (hFreeCof _ hCofX) (hFreeCof _ hCofY)
    (a := G.map ((freeMarkedDiagramFunctor p00).map
      (MarkedSimplicialPresheafDiagram.component (latchingDiagMapMor f) p00)))
    (b := G.map ((freeMarkedDiagramFunctor p00).map
      (MarkedSimplicialPresheafDiagram.component f p00)))
    (c := G.map (latchingDiagMapMor f))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← G.map_comp, ← G.map_comp, ← Functor.map_comp, ← Functor.map_comp, hnat_comp]
  · rw [← G.map_comp, ← G.map_comp]
    congr 1
    apply ((freeMarkedDiagramAdjunction p00).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp, Category.comp_id]
    rfl
  · change G.map (((freeMarkedDiagramAdjunction p00).homEquiv (X.value p00) X).symm
        (𝟙 (X.value p00))) ≫ G.map f = _
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    apply ((freeMarkedDiagramAdjunction p00).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp, Category.comp_id]
    rfl
  · change G.map (latchingDiagMap X) ≫ G.map f = _
    rw [← G.map_comp, ← G.map_comp, latchingDiagMapMor_comm]
  · exact MarkedSSet.absoluteCartesianEquivalences.of_isIso _
  · exact hFreeEquiv _ h00
  · exact MarkedSSet.absoluteCartesianEquivalences.of_isIso _

/-! ### Section 4: General cosieve invariance in `MarkedSSetOver S` -/

/-- Relative skeletal boundary attachment in `MarkedSSetOver S` for an arbitrary monomorphism
`e : U ⟶ X`. -/
private theorem isPushout_markedOver_flat_attach_mono {S U X : SSet.{u}} (e : U ⟶ X) [Mono e]
    (p : X ⟶ S) (n : ℕ) :
    let I := SSet.relativeCellComplexOfMono.Cell e n
    let A : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (MarkedSSet.flat.obj (∂Δ[n] : SSet.{u}))
        (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫ (SSet.skeletonOfMono e n).ι ≫ p)
    let B : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[n] : SSet.{u}))
        (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
          (SSet.skeletonOfMono e (n + 1)).ι ≫ p)
    let f : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun idx ↦
      Over.homMk (MarkedSSet.flat.map (SSet.boundary n).ι) (by
        apply MarkedSSet.hom_ext
        have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
        have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
        simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
          SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
        have hmono : SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι =
            (SSet.skeletonOfMono e n).ι := Subcomplex.homOfLE_ι _
        change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
          SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
          idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
            (SSet.skeletonOfMono e n).ι ≫ p
        rw [← Category.assoc idx.ιSigmaStdSimplex, ← Category.assoc (SSet.boundary n).ι,
          ← hidx, Category.assoc, Category.assoc, reassoc_of% hmono])
    let g : (∐ A) ⟶ MarkedSSetOver.mk (MarkedSSet.flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (MarkedSSet.flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let i : (∐ B) ⟶ MarkedSSetOver.mk (MarkedSSet.flat.obj (SSet.skeletonOfMono e (n + 1)))
        ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (MarkedSSet.flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let j : MarkedSSetOver.mk (MarkedSSet.flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) ⟶
        MarkedSSetOver.mk (MarkedSSet.flat.obj (SSet.skeletonOfMono e (n + 1)))
          ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Over.homMk (MarkedSSet.flat.map (SSet.relativeCellComplexOfMono.r e n))
        (MarkedSSet.hom_ext (by
          change SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
            (SSet.skeletonOfMono e n).ι ≫ p
          rw [← Category.assoc, Subcomplex.homOfLE_ι]))
    IsPushout f g i j := by
  intro I A B f g i j
  have hw : f ≫ i = g ≫ j := by
    apply Limits.Sigma.hom_ext
    intro idx
    have hf1 : Limits.Sigma.ι A idx ≫ f =
        Over.homMk (U := A idx) (V := B idx) (MarkedSSet.flat.map (SSet.boundary n).ι)
          (MarkedSSet.hom_ext (by
            have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
            have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
            simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
              SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
            change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
              SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
              idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
                (SSet.skeletonOfMono e n).ι ≫ p
            have h1 : (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
                SSet.relativeCellComplexOfMono.b e n =
                idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
                  SSet.relativeCellComplexOfMono.r e n := by
              simpa only [Category.assoc] using hidx.symm
            rw [reassoc_of% h1, Subcomplex.homOfLE_ι_assoc])) ≫
        Limits.Sigma.ι B idx := Limits.Sigma.ι_map _ idx
    have hi1 : Limits.Sigma.ι B idx ≫ i =
        Over.homMk (MarkedSSet.flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _)) := Limits.Sigma.ι_comp_desc _ idx
    have hg1 : Limits.Sigma.ι A idx ≫ g =
        Over.homMk (MarkedSSet.flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _)) := Limits.Sigma.ι_comp_desc _ idx
    rw [← Category.assoc, hf1, Category.assoc, hi1]
    conv_rhs => rw [← Category.assoc, hg1]
    apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext
    have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
    have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
    simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
      SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
    change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n =
      (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n) ≫
        SSet.relativeCellComplexOfMono.r e n
    simpa only [Category.assoc] using hidx.symm
  let Uf := Over.forget (MarkedSSet.sharp.obj S)
  let hA : IsColimit (Cofan.mk (∐ A).left.obj fun idx ↦ (Limits.Sigma.ι A idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (Uf ⋙ MarkedSSet.forget) A
  let hB : IsColimit (Cofan.mk (∐ B).left.obj fun idx ↦ (Limits.Sigma.ι B idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (Uf ⋙ MarkedSSet.forget) B
  let eA : SSet.relativeCellComplexOfMono.sigmaBoundary e n ≅ (∐ A).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (∂Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hA
  let eB : SSet.relativeCellComplexOfMono.sigmaStdSimplex e n ≅ (∐ B).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hB
  have hf_comm : eA.hom ≫ f.left.hom = SSet.relativeCellComplexOfMono.l e n ≫ eB.hom := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h1, SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc, h2]
    change (Limits.Sigma.ι A idx ≫ f).left.hom =
      (SSet.boundary n).ι ≫ (Limits.Sigma.ι B idx).left.hom
    rw [Limits.Sigma.ι_map]
    rfl
  have hg_comm : eA.hom ≫ g.left.hom = SSet.relativeCellComplexOfMono.t e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    rw [← Category.assoc, h1]
    change (Limits.Sigma.ι A idx ≫ g).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hi_comm : eB.hom ≫ i.left.hom = SSet.relativeCellComplexOfMono.b e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h2]
    change (Limits.Sigma.ι B idx ≫ i).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hpush_sset : IsPushout f.left.hom g.left.hom i.left.hom j.left.hom :=
    IsPushout.of_iso (SSet.relativeCellComplexOfMono.isPushout e n).flip eA eB (Iso.refl _) (Iso.refl _)
      hf_comm.symm (by simpa using hg_comm.symm) (by simpa using hi_comm.symm)
      (by simp [j])
  have hpush_marked : IsPushout f.left g.left i.left j.left :=
    MarkedSSet.isPushout_of_isPushout_hom hpush_sset fun _ ⟨v, hv⟩ ↦ Or.inr (Or.inr ⟨v, hv⟩)
  exact MarkedSSet.isPushout_markedOver_of_forget hw hpush_marked

/-- Pushout of an isomorphism along any morphism is an isomorphism. -/
private theorem isIso_inr_of_isPushout_top {C : Type*} [Category C]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z}
    (h : IsPushout f g inl inr) [IsIso f] : IsIso inr :=
  ⟨⟨h.desc (inv f ≫ g) (𝟙 Y) (by simp),
    h.inr_desc _ _ _,
    h.hom_ext
      (by
        have h1 := h.inl_desc (inv f ≫ g) (𝟙 Y) (by simp)
        conv_rhs => rw [Category.comp_id]
        rw [← Category.assoc, h1]
        exact (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq f).mpr h.w.symm))
      (by
        have h2 := h.inr_desc (inv f ≫ g) (𝟙 Y) (by simp)
        conv_rhs => rw [Category.comp_id]
        rw [← Category.assoc, h2, Category.id_comp])⟩⟩

/-- **General cosieve invariance in `MarkedSSetOver S`**: if `i : A ⟶ M` is a monomorphism in
`MarkedSSetOver S` such that every simplex of `M` not in the image of `i`, and every marked edge
of `M` not coming from a marked edge of `A`, has initial vertex mapping to an object `w : B` with
`IsInitial (u ⟶[SSet] w)`, then `(St⁺_φ(i))(u)` is an isomorphism! -/
theorem isIso_coherentMarkedStraightening_cosieve_component
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B) (u : B)
    {A M : MarkedSSetOver S} (i : A ⟶ M) [Mono i.left.hom]
    (hCells : ∀ (n : ℕ) (α : (Δ[n] : SSet.{u}) ⟶ M.left.obj),
      SSet.yonedaEquiv α ∉ (Subcomplex.range i.left.hom).obj (op ⦋n⦌) →
      Nonempty (Limits.IsInitial (u ⟶[SSet.{u}] straighteningLabel (α ≫ M.hom.hom) φ (stdSimplex.obj₀Equiv.symm 0))))
    (hMarks : ∀ (f : (Δ[1] : SSet.{u}) ⟶ M.left.obj), f ∈ M.left.marked →
      (∃ fA : (Δ[1] : SSet.{u}) ⟶ A.left.obj, fA ∈ A.left.marked ∧ fA ≫ i.left.hom = f) ∨
      (∃ v : M.left.obj _⦋0⦌, SSet.const v = f) ∨
      Nonempty (Limits.IsInitial (u ⟶[SSet.{u}] straighteningLabel (f ≫ M.hom.hom) φ (stdSimplex.obj₀Equiv.symm 0)))) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map i) u) := by
  let G : MarkedSSetOver S ⥤ MarkedSSet.{u} :=
    coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt u
  have : PreservesColimitsOfSize.{u, u} G := inferInstance
  let e : A.left.obj ⟶ M.left.obj := i.left.hom
  let p : M.left.obj ⟶ S := M.hom.hom
  -- Step 1: Flat inclusion `A.left.obj♭ ⟶ M.left.obj♭` maps to an iso under `G`.
  let jFlat : MarkedSSetOver.mk (MarkedSSet.flat.obj A.left.obj) (e ≫ p) ⟶
      MarkedSSetOver.mk (MarkedSSet.flat.obj M.left.obj) p :=
    Over.homMk (MarkedSSet.flat.map e) (MarkedSSet.hom_ext rfl)
  have hFlatIso : IsIso (G.map jFlat) := by
    -- Factor `e` through `skeletonOfMono e 0 = Subcomplex.range e`, then take the colimit over `ℕ`!
    let skDiag : ℕ ⥤ MarkedSSetOver S :=
      { obj := fun n ↦ MarkedSSetOver.mk (MarkedSSet.flat.obj (SSet.skeletonOfMono e n))
          ((SSet.skeletonOfMono e n).ι ≫ p)
        map := fun {m n} h ↦ Over.homMk (MarkedSSet.flat.map (Subcomplex.homOfLE
            ((SSet.skeletonOfMono e).monotone (leOfHom h))))
          (MarkedSSet.hom_ext (by
            change Subcomplex.homOfLE ((SSet.skeletonOfMono e).monotone (leOfHom h)) ≫
              (SSet.skeletonOfMono e n).ι ≫ p = (SSet.skeletonOfMono e m).ι ≫ p
            rw [← Category.assoc, Subcomplex.homOfLE_ι]))
        map_id := fun _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext (Subcomplex.homOfLE_refl _))
        map_comp := fun f g ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext
          (Subcomplex.homOfLE_comp ((SSet.skeletonOfMono e).monotone (leOfHom f))
            ((SSet.skeletonOfMono e).monotone (leOfHom g)))) }
    have hStep (n : ℕ) : IsIso (G.map (skDiag.map (homOfLE (Nat.le_succ n)))) := by
      have hpo := (isPushout_markedOver_flat_attach_mono e p n).map G
      -- Each summand of `f` maps to an iso under `G` by M4a `isIso_coherentMarkedStraightening_boundary_component`!
      have hSummand (idx : SSet.relativeCellComplexOfMono.Cell e n) :
          IsIso (G.map (MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary n).ι)
            (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
              (SSet.skeletonOfMono e (n + 1)).ι ≫ p))) := by
        apply isIso_coherentMarkedStraightening_boundary_component φ u n
          (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
            (SSet.skeletonOfMono e (n + 1)).ι ≫ p)
        let α : (Δ[n] : SSet.{u}) ⟶ M.left.obj :=
          idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
            (SSet.skeletonOfMono e (n + 1)).ι
        have hnot : SSet.yonedaEquiv α ∉ (Subcomplex.range e).obj (op ⦋n⦌) := by
          have hmem := idx.notMem
          intro hrange
          have hα : SSet.yonedaEquiv α = idx.simplex := by
            have hb : idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
                (SSet.skeletonOfMono e (n + 1)).ι = SSet.yonedaEquiv.symm idx.simplex := by
              rw [← Category.assoc]
              exact idx.ι_b_ι
            change SSet.yonedaEquiv (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
              (SSet.skeletonOfMono e (n + 1)).ι) = idx.simplex
            rw [hb, Equiv.apply_symm_apply]
          rw [hα] at hrange
          exact hmem hrange
        exact Classical.choice (by simpa only [α, Category.assoc] using hCells n α hnot)
      -- Hence the coproduct map maps to an iso under `G`!
      let A : SSet.relativeCellComplexOfMono.Cell e n → MarkedSSetOver S := fun idx ↦
        MarkedSSetOver.mk (MarkedSSet.flat.obj (∂Δ[n] : SSet.{u}))
          (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
            (SSet.skeletonOfMono e n).ι ≫ p)
      let B : SSet.relativeCellComplexOfMono.Cell e n → MarkedSSetOver S := fun idx ↦
        MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[n] : SSet.{u}))
          (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
            (SSet.skeletonOfMono e (n + 1)).ι ≫ p)
      let wIdx (idx : SSet.relativeCellComplexOfMono.Cell e n) :
          MarkedSSet.flat.map (SSet.boundary n).ι ≫ (B idx).hom = (A idx).hom :=
        MarkedSSet.hom_ext (by
          have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
          have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
          simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
            SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
          change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
            SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
            idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
              (SSet.skeletonOfMono e n).ι ≫ p
          have h1 : (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
              SSet.relativeCellComplexOfMono.b e n =
              idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
                SSet.relativeCellComplexOfMono.r e n := by
            simpa only [Category.assoc] using hidx.symm
          rw [reassoc_of% h1, Subcomplex.homOfLE_ι_assoc])
      let fStep : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun idx ↦
        Over.homMk (U := A idx) (V := B idx) (MarkedSSet.flat.map (SSet.boundary n).ι) (wIdx idx)
      have hCoprodIso : IsIso (G.map fStep) := by
        let hGA := isColimitOfHasCoproductOfPreservesColimit G A
        let hGB := isColimitOfHasCoproductOfPreservesColimit G B
        let eGA : (∐ fun idx ↦ G.obj (A idx)) ≅ G.obj (∐ A) :=
          (coproductIsCoproduct _).coconePointUniqueUpToIso hGA
        let eGB : (∐ fun idx ↦ G.obj (B idx)) ≅ G.obj (∐ B) :=
          (coproductIsCoproduct _).coconePointUniqueUpToIso hGB
        have hEqIdx (idx : SSet.relativeCellComplexOfMono.Cell e n) :
            A idx = MarkedSSetOver.mk (MarkedSSet.flat.obj (∂Δ[n] : SSet.{u}))
              ((MarkedSSet.flat.map (SSet.boundary n).ι).hom ≫
                idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
                  (SSet.skeletonOfMono e (n + 1)).ι ≫ p) := by
          dsimp only [A, MarkedSSetOver.mk]
          congr 1
          exact (wIdx idx).symm
        have hIsoIdx (idx : SSet.relativeCellComplexOfMono.Cell e n) :
            IsIso (G.map (Over.homMk (U := A idx) (V := B idx)
              (MarkedSSet.flat.map (SSet.boundary n).ι) (wIdx idx))) := by
          have heq : Over.homMk (U := A idx) (V := B idx) (MarkedSSet.flat.map (SSet.boundary n).ι)
              (wIdx idx) =
              eqToHom (hEqIdx idx) ≫ MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary n).ι)
                (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
                  (SSet.skeletonOfMono e (n + 1)).ι ≫ p) := by
            apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext
            have hL : (eqToHom (hEqIdx idx)).left.hom = 𝟙 _ := by
              have hobj : ∀ {X Y : MarkedSSetOver S} (h : X = Y),
                  (eqToHom h).left.hom = eqToHom (congrArg (fun Z ↦ Z.left.obj) h) := by
                rintro _ _ rfl; rfl
              rw [hobj, eqToHom_refl]
            change (SSet.boundary n).ι = (eqToHom (hEqIdx idx)).left.hom ≫ (SSet.boundary n).ι
            rw [hL, Category.id_comp]
          rw [heq, G.map_comp]
          have := hSummand idx
          infer_instance
        have hcomm : eGA.hom ≫ G.map fStep =
            (Limits.Sigma.map fun idx ↦ G.map (Over.homMk (U := A idx) (V := B idx)
              (MarkedSSet.flat.map (SSet.boundary n).ι) (wIdx idx))) ≫ eGB.hom := by
          apply Limits.Sigma.hom_ext
          intro idx
          have h1 : Limits.Sigma.ι (fun idx ↦ G.obj (A idx)) idx ≫ eGA.hom =
              G.map (Limits.Sigma.ι A idx) :=
            (coproductIsCoproduct (fun idx ↦ G.obj (A idx))).comp_coconePointUniqueUpToIso_hom
              hGA ⟨idx⟩
          have h2 : Limits.Sigma.ι (fun idx ↦ G.obj (B idx)) idx ≫ eGB.hom =
              G.map (Limits.Sigma.ι B idx) :=
            (coproductIsCoproduct (fun idx ↦ G.obj (B idx))).comp_coconePointUniqueUpToIso_hom
              hGB ⟨idx⟩
          rw [← Category.assoc, h1, ← G.map_comp]
          dsimp only [fStep]
          rw [Limits.Sigma.ι_map, G.map_comp, ← h2, ← Category.assoc]
          symm
          rw [Limits.Sigma.ι_map_assoc, Category.assoc]
        have : IsIso (Limits.Sigma.map fun idx ↦ G.map (Over.homMk (U := A idx) (V := B idx)
            (MarkedSSet.flat.map (SSet.boundary n).ι) (wIdx idx))) := by
          have (idx : SSet.relativeCellComplexOfMono.Cell e n) := hIsoIdx idx
          infer_instance
        have : IsIso (eGA.hom ≫ G.map fStep) :=
          hcomm.symm ▸ inferInstance
        exact IsIso.of_isIso_comp_left eGA.hom _
      exact isIso_inr_of_isPushout_top hpo
    -- By induction, `G.map (skDiag.map (homOfLE (Nat.zero_le n)))` is an iso for every `n : ℕ`!
    have hZeroToN (n : ℕ) : IsIso (G.map (skDiag.map (homOfLE (Nat.zero_le n)))) := by
      induction n with
      | zero =>
        change IsIso (G.map (skDiag.map (𝟙 0)))
        rw [skDiag.map_id, G.map_id]
        infer_instance
      | succ n ih =>
        have hcomp : homOfLE (Nat.zero_le (n + 1)) =
            homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) := rfl
        rw [hcomp, skDiag.map_comp, G.map_comp]
        have := ih
        have := hStep n
        infer_instance
    -- The cocone `skDiag ⟶ flat M.left.obj` is a colimit in `MarkedSSetOver S`, hence preserved by `G`!
    let cM : Cocone skDiag :=
      { pt := MarkedSSetOver.mk (MarkedSSet.flat.obj M.left.obj) p
        ι :=
          { app := fun n ↦ Over.homMk (MarkedSSet.flat.map (SSet.skeletonOfMono e n).ι)
              (MarkedSSet.hom_ext rfl)
            naturality := fun m n h ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext (by
              change Subcomplex.homOfLE ((SSet.skeletonOfMono e).monotone (leOfHom h)) ≫
                (SSet.skeletonOfMono e n).ι = (SSet.skeletonOfMono e m).ι ≫ 𝟙 _
              rw [Subcomplex.homOfLE_ι, Category.comp_id])) } }
    have hcM : IsColimit cM := by
      let Scomp := SSet.relativeCellComplexOfMono e
      let hcFlat := isColimitOfPreserves MarkedSSet.flat Scomp.isColimit
      let sc (s : Cocone skDiag) : Cocone (Scomp.F ⋙ MarkedSSet.flat) :=
        { pt := s.pt.left
          ι :=
            { app := fun n ↦ (s.ι.app n).left
              naturality := fun _ _ f ↦ congrArg (fun k ↦ k.left) (s.ι.naturality f) } }
      refine
        { desc := fun s ↦ Over.homMk
            (hcFlat.desc (sc s))
            (MarkedSSet.hom_ext (by
              have hU := isColimitOfPreserves MarkedSSet.forget hcFlat
              apply hU.hom_ext
              intro n
              have hf := congrArg MarkedSSet.Hom.hom (hcFlat.fac (sc s) n)
              rw [MarkedSSet.comp_hom, ← Category.assoc]
              change ((MarkedSSet.flat.mapCocone { pt := M.left.obj, ι := Scomp.incl }).ι.app n ≫
                hcFlat.desc (sc s)).hom ≫ s.pt.hom.hom = _
              rw [hf]
              exact congrArg MarkedSSet.Hom.hom (Over.w (s.ι.app n))))
          fac := fun s n ↦ by
            apply Over.OverMorphism.ext
            exact hcFlat.fac (sc s) n
          uniq := fun s m hm ↦ by
            apply Over.OverMorphism.ext
            apply hcFlat.hom_ext
            intro n
            exact (congrArg (fun k ↦ k.left) (hm n)).trans (hcFlat.fac (sc s) n).symm }
    have hGcM : IsColimit (G.mapCocone cM) := isColimitOfPreserves G hcM
    -- Since every transition map from `0` to `n` is an iso, `(G.mapCocone cM).ι.app 0` is an iso!
    have h0Iso : IsIso (G.map (cM.ι.app 0)) := by
      let invCocone : Cocone (skDiag ⋙ G) :=
        { pt := G.obj (skDiag.obj 0)
          ι :=
            { app := fun n ↦ have := hZeroToN n; inv (G.map (skDiag.map (homOfLE (Nat.zero_le n))))
              naturality := fun m n h ↦ by
                have := hZeroToN m; have := hZeroToN n
                change (skDiag ⋙ G).map h ≫ inv _ = inv _ ≫ 𝟙 _
                rw [Category.comp_id]
                apply (cancel_epi (G.map (skDiag.map (homOfLE (Nat.zero_le m))))).1
                rw [← Category.assoc]
                change (G.map (skDiag.map (homOfLE (Nat.zero_le m))) ≫ G.map (skDiag.map h)) ≫
                  inv _ = _
                rw [← G.map_comp, ← skDiag.map_comp, IsIso.hom_inv_id, IsIso.hom_inv_id] } }
      refine ⟨⟨hGcM.desc invCocone, ?_, ?_⟩⟩
      · have h0 := hGcM.fac invCocone 0
        change G.map (cM.ι.app 0) ≫ hGcM.desc invCocone =
          inv (G.map (skDiag.map (homOfLE (Nat.zero_le 0)))) at h0
        rw [h0]
        have : G.map (skDiag.map (homOfLE (Nat.zero_le 0))) = 𝟙 _ := by
          change G.map (skDiag.map (𝟙 0)) = 𝟙 _
          rw [skDiag.map_id, G.map_id]
        apply (cancel_epi (G.map (skDiag.map (homOfLE (Nat.zero_le 0))))).1
        rw [IsIso.hom_inv_id, this, Category.comp_id]
      · apply hGcM.hom_ext
        intro n
        change (G.mapCocone cM).ι.app n ≫ hGcM.desc invCocone ≫ G.map (cM.ι.app 0) =
          (G.mapCocone cM).ι.app n ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, hGcM.fac invCocone n]
        have := hZeroToN n
        apply (cancel_epi (G.map (skDiag.map (homOfLE (Nat.zero_le n))))).1
        rw [IsIso.hom_inv_id_assoc]
        symm
        change G.map (skDiag.map (homOfLE (Nat.zero_le n))) ≫ G.map (cM.ι.app n) = G.map (cM.ι.app 0)
        rw [← G.map_comp]
        have hnat := congrArg G.map (cM.ι.naturality (homOfLE (Nat.zero_le n)))
        simp only [Functor.const_obj_map] at hnat
        exact hnat
    -- Finally, `e` factors as `A.left.obj ≅ skeletonOfMono e 0 ⟶ M.left.obj`!
    let e0 : A.left.obj ≅ (SSet.skeletonOfMono e 0).toSSet :=
      (asIso (Subcomplex.toRange e)) ≪≫ Subcomplex.eqToIso (SSet.skeletonOfMono_zero e).symm
    have he0_ι : e0.hom ≫ (SSet.skeletonOfMono e 0).ι = e := by
      dsimp only [e0, Iso.trans_hom]
      rw [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
      exact Subcomplex.toRange_ι e
    let e0Over : MarkedSSetOver.mk (MarkedSSet.flat.obj A.left.obj) (e ≫ p) ≅ skDiag.obj 0 :=
      Over.isoMk (MarkedSSet.flat.mapIso e0) (MarkedSSet.hom_ext (by
        change e0.hom ≫ (SSet.skeletonOfMono e 0).ι ≫ p = e ≫ p
        rw [← Category.assoc, he0_ι]))
    have hfac : jFlat = e0Over.hom ≫ cM.ι.app 0 := by
      apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext
      exact he0_ι.symm
    rw [hfac, G.map_comp]
    infer_instance
  -- Step 2: Push out `jFlat` along `A.left.obj♭ ⟶ A` to get `A ⟶ M'`!
  let M'left : MarkedSSet.{u} :=
    MarkedSSet.ofEdges M.left.obj
      { f | ∃ fA : (Δ[1] : SSet.{u}) ⟶ A.left.obj, fA ∈ A.left.marked ∧ fA ≫ e = f }
  let M' : MarkedSSetOver S := MarkedSSetOver.mk M'left p
  let i₁ : A ⟶ M' :=
    Over.homMk
      { hom := e
        map_mem := fun {fA} hfA ↦ Or.inl ⟨fA, hfA, rfl⟩ }
      (MarkedSSet.hom_ext (Over.w i |> congrArg MarkedSSet.Hom.hom))
  let i₂ : M' ⟶ M :=
    Over.homMk
      { hom := 𝟙 M.left.obj
        map_mem := fun {f} hf ↦ by
          rcases hf with ⟨fA, hfA, rfl⟩ | ⟨v, rfl⟩
          · exact (Category.comp_id (fA ≫ e)).symm ▸ i.left.map_mem hfA
          · exact (Category.comp_id (SSet.const v)).symm ▸ M.left.const_mem v }
      (MarkedSSet.hom_ext (Category.id_comp p))
  have hi_fac : i = i₁ ≫ i₂ := Over.OverMorphism.ext (MarkedSSet.hom_ext (Category.comp_id e).symm)
  have hi₁_iso : IsIso (G.map i₁) := by
    let gA : MarkedSSetOver.mk (MarkedSSet.flat.obj A.left.obj) (e ≫ p) ⟶ A :=
      Over.homMk ((MarkedSSet.flatHomEquiv A.left.obj A.left).symm (𝟙 _))
        (MarkedSSet.hom_ext (by
          change 𝟙 _ ≫ A.hom.hom = e ≫ p
          rw [Category.id_comp]
          exact (congrArg MarkedSSet.Hom.hom (Over.w i)).symm))
    let gM' : MarkedSSetOver.mk (MarkedSSet.flat.obj M.left.obj) p ⟶ M' :=
      Over.homMk ((MarkedSSet.flatHomEquiv M.left.obj M'left).symm (𝟙 _))
        (MarkedSSet.hom_ext (Category.id_comp _))
    have hw : jFlat ≫ gM' = gA ≫ i₁ :=
      Over.OverMorphism.ext (MarkedSSet.hom_ext (by
        change e ≫ 𝟙 _ = 𝟙 _ ≫ e
        rw [Category.comp_id, Category.id_comp]))
    have hpo_sset : IsPushout jFlat.left.hom gA.left.hom gM'.left.hom i₁.left.hom := by
      have : IsIso gA.left.hom := inferInstanceAs (IsIso (𝟙 A.left.obj))
      have : IsIso gM'.left.hom := inferInstanceAs (IsIso (𝟙 M.left.obj))
      exact IsPushout.of_vert_isIso ⟨congrArg (fun k ↦ k.left.hom) hw⟩
    have hpo_marked : IsPushout jFlat.left gA.left gM'.left i₁.left :=
      MarkedSSet.isPushout_of_isPushout_hom hpo_sset fun f hf ↦ by
        rcases hf with ⟨fA, hfA, rfl⟩ | ⟨v, rfl⟩
        · exact Or.inr (Or.inl ⟨fA, hfA, rfl⟩)
        · exact Or.inr (Or.inr ⟨v, rfl⟩)
    have hpo : IsPushout jFlat gA gM' i₁ :=
      MarkedSSet.isPushout_markedOver_of_forget hw hpo_marked
    exact isIso_inr_of_isPushout_top (hpo.map G)
  -- Step 3: `i₂ : M' ⟶ M` attaches `Δ[1]♭ ↪ Δ[1]♯` over marked edges of `M` not in `M'`!
  have hi₂_iso : IsIso (G.map i₂) := by
    let Eidx := { f : (Δ[1] : SSet.{u}) ⟶ M.left.obj // f ∈ M.left.marked ∧ f ∉ M'left.marked }
    let Dom : Eidx → MarkedSSetOver S := fun f ↦
      MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[1] : SSet.{u}))
        ((MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})).hom ≫ f.1 ≫ p)
    let Cod : Eidx → MarkedSSetOver S := fun f ↦
      MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) (f.1 ≫ p)
    let fMap : (∐ Dom) ⟶ (∐ Cod) := Limits.Sigma.map fun f ↦
      MarkedSSet.sliceCell (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) (f.1 ≫ p)
    let gMap : (∐ Dom) ⟶ M' :=
      Limits.Sigma.desc fun f ↦ Over.homMk
        ((MarkedSSet.flatHomEquiv (Δ[1] : SSet.{u}) M'left).symm f.1)
        (MarkedSSet.hom_ext (Category.id_comp _).symm)
    let kMap : (∐ Cod) ⟶ M :=
      Limits.Sigma.desc fun f ↦ Over.homMk
        { hom := f.1
          map_mem := fun {h} _ ↦ by
            rcases edge_of_stdSimplex_one h with rfl | ⟨v, rfl⟩
            · rw [Category.id_comp]; exact f.2.1
            · rw [sset_const_comp]; exact M.left.const_mem _ }
        (MarkedSSet.hom_ext rfl)
    have hw : fMap ≫ kMap = gMap ≫ i₂ := by
      apply Limits.Sigma.hom_ext; intro f
      rw [← Category.assoc, ← Category.assoc]
      dsimp only [fMap, gMap, kMap]
      rw [Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc]
      apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext
      change 𝟙 _ ≫ f.1 = f.1 ≫ 𝟙 _
      simp
    have hf_iso_sset : IsIso fMap.left.hom := by
      let Uf := Over.forget (MarkedSSet.sharp.obj S)
      let hD := isColimitOfHasCoproductOfPreservesColimit (Uf ⋙ MarkedSSet.forget) Dom
      let hC := isColimitOfHasCoproductOfPreservesColimit (Uf ⋙ MarkedSSet.forget) Cod
      let eDC : (∐ Dom).left.obj ≅ (∐ Cod).left.obj := hD.coconePointUniqueUpToIso hC
      have heq : fMap.left.hom = eDC.hom := by
        apply hD.hom_ext; intro ⟨f⟩
        have h1 : (Limits.Sigma.ι Dom f).left.hom ≫ fMap.left.hom = (Limits.Sigma.ι Cod f).left.hom := by
          change (Limits.Sigma.ι Dom f ≫ fMap).left.hom = _
          rw [Limits.Sigma.ι_map]; exact Category.id_comp _
        exact h1.trans (hD.comp_coconePointUniqueUpToIso_hom hC ⟨f⟩).symm
      rw [heq]; infer_instance
    have hpo_sset : IsPushout fMap.left.hom gMap.left.hom kMap.left.hom i₂.left.hom := by
      have : IsIso i₂.left.hom := inferInstanceAs (IsIso (𝟙 M.left.obj))
      exact IsPushout.of_horiz_isIso ⟨congrArg (fun k ↦ k.left.hom) hw⟩
    have hpo_marked : IsPushout fMap.left gMap.left kMap.left i₂.left :=
      MarkedSSet.isPushout_of_isPushout_hom hpo_sset fun f hf ↦ by
        by_cases hM' : f ∈ M'left.marked
        · exact Or.inr (Or.inl ⟨f, hM', Category.comp_id f⟩)
        · refine Or.inl ⟨(Limits.Sigma.ι Cod ⟨f, hf, hM'⟩).left.hom, ?_, ?_⟩
          · have hm := (Limits.Sigma.ι Cod ⟨f, hf, hM'⟩).left.map_mem
              (e := 𝟙 (Δ[1] : SSet.{u})) trivial
            rwa [Category.id_comp] at hm
          · change (Limits.Sigma.ι Cod ⟨f, hf, hM'⟩ ≫ kMap).left.hom = f
            rw [Limits.Sigma.ι_comp_desc]; rfl
    have hpo : IsPushout fMap gMap kMap i₂ :=
      MarkedSSet.isPushout_markedOver_of_forget hw hpo_marked
    -- Every summand of `fMap` maps to an iso under `G` by M4a `isIso_coherentMarkedStraightening_markEdge_component`!
    have hSummand (f : Eidx) :
        IsIso (G.map (MarkedSSet.sliceCell (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u}))
          (f.1 ≫ p))) := by
      apply isIso_coherentMarkedStraightening_markEdge_component φ u (f.1 ≫ p)
      exact Classical.choice (by
        rcases hMarks f.1 f.2.1 with ⟨fA, hfA, hfEq⟩ | ⟨v, hv⟩ | hinit
        · exact (f.2.2 (Or.inl ⟨fA, hfA, hfEq⟩)).elim
        · exact (f.2.2 (Or.inr ⟨v, hv⟩)).elim
        · exact hinit)
    have hCoprodIso : IsIso (G.map fMap) := by
      let hGD := isColimitOfHasCoproductOfPreservesColimit G Dom
      let hGC := isColimitOfHasCoproductOfPreservesColimit G Cod
      let eGD : (∐ fun f ↦ G.obj (Dom f)) ≅ G.obj (∐ Dom) :=
        (coproductIsCoproduct _).coconePointUniqueUpToIso hGD
      let eGC : (∐ fun f ↦ G.obj (Cod f)) ≅ G.obj (∐ Cod) :=
        (coproductIsCoproduct _).coconePointUniqueUpToIso hGC
      have hcomm : eGD.hom ≫ G.map fMap =
          (Limits.Sigma.map fun f : Eidx ↦ G.map (MarkedSSet.sliceCell
            (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) (f.1 ≫ p))) ≫ eGC.hom := by
        apply Limits.Sigma.hom_ext; intro f
        have h1 : Limits.Sigma.ι (fun f ↦ G.obj (Dom f)) f ≫ eGD.hom = G.map (Limits.Sigma.ι Dom f) :=
          (coproductIsCoproduct (fun f ↦ G.obj (Dom f))).comp_coconePointUniqueUpToIso_hom
            hGD ⟨f⟩
        have h2 : Limits.Sigma.ι (fun f ↦ G.obj (Cod f)) f ≫ eGC.hom = G.map (Limits.Sigma.ι Cod f) :=
          (coproductIsCoproduct (fun f ↦ G.obj (Cod f))).comp_coconePointUniqueUpToIso_hom
            hGC ⟨f⟩
        rw [← Category.assoc, h1, ← G.map_comp]
        dsimp only [fMap]
        rw [Limits.Sigma.ι_map, G.map_comp, ← h2, ← Category.assoc]
        symm
        rw [Limits.Sigma.ι_map_assoc, Category.assoc]
      have : IsIso (Limits.Sigma.map fun f : Eidx ↦ G.map (MarkedSSet.sliceCell
          (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) (f.1 ≫ p))) := by
        have (f : Eidx) := hSummand f
        infer_instance
      have : IsIso (eGD.hom ≫ G.map fMap) := hcomm.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left eGD.hom _
    exact isIso_inr_of_isPushout_top (hpo.map G)
  change IsIso (G.map i)
  rw [hi_fac, G.map_comp]
  infer_instance

/-! ### Section 5: Isomorphism of the universal edge-edge comparison at `(v₁, v₁)`, `(v₀, v₁)`, `(v₁, v₀)` and latching cofibration -/

/-- The point `{1}` over `Δ[1]`. -/
private abbrev pointOneOver : MarkedSSetOver (Δ[1] : SSet.{u}) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (stdSimplex.δ (0 : Fin 2))

/-- The inclusion `{1}♭ ↪ E` over `Δ[1]` for `E ∈ {intervalFlatOver, intervalSharpOver}`. -/
private def pointOneIncl (E : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver) : pointOneOver.{u} ⟶ E :=
  Over.homMk
    ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) E.left).symm
      (stdSimplex.δ (0 : Fin 2) ≫ eqToHom (by rcases hE with rfl | rfl <;> rfl)))
    (MarkedSSet.hom_ext (by rcases hE with rfl | rfl <;> exact Category.comp_id _))

private theorem pointOneIncl_left_hom (E : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver) :
    (pointOneIncl E hE).left.hom =
      stdSimplex.δ (0 : Fin 2) ≫ eqToHom (by rcases hE with rfl | rfl <;> rfl) := rfl

private theorem stdSimplex_eval_zero {n : ℕ} (α : (Δ[n] : SSet.{u}) ⟶ Δ[1]) :
    (stdSimplex.objEquiv (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).toOrderHom 0 =
      (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 := by
  have h : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (Δ[1] : SSet.{u}).map (⦋0⦌.const ⦋n⦌ 0).op (SSet.yonedaEquiv α) := by
    have hnat := ConcreteCategory.congr_hom (α.naturality (⦋0⦌.const ⦋n⦌ 0).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    exact hnat
  rw [h]
  rfl

private theorem isIso_pointOneIncl_v₁ (E : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI).map (pointOneIncl E hE)) intervalV₁) := by
  rcases hE with rfl | rfl
  · -- `E = intervalFlatOver`
    have : Mono (pointOneIncl intervalFlatOver (Or.inl rfl)).left.hom := by
      change Mono (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _)
      rw [Category.comp_id]; infer_instance
    refine isIso_coherentMarkedStraightening_cosieve_component idI intervalV₁
      (pointOneIncl intervalFlatOver (Or.inl rfl)) (fun n α hnot ↦ ?_) (fun f hf ↦ ?_)
    · have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 = 0 := by
        by_contra hne
        have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 = 1 := by
          rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 with ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact (hne (Fin.ext (by simp [h]))).elim
          | 1, _ => exact Fin.ext (by simp)
        apply hnot
        refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), ?_⟩
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i
        have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom i := by
          rw [← h1]
          exact (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom.monotone (Fin.zero_le i)
        have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom i = 1 :=
          le_antisymm (Fin.le_last _) hle
        exact congrArg Fin.val hi1.symm
      have hlab : straighteningLabel (α ≫ (Over.hom intervalFlatOver).hom) idI
          (stdSimplex.obj₀Equiv.symm 0) = intervalV₀ := by
        change vertex coherentRealization coherentRealizationObjectsIso
          ((α ≫ 𝟙 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = intervalV₀
        rw [Category.comp_id]
        congr 1
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i
        exact congrArg Fin.val ((stdSimplex_eval_zero α).trans h0)
      exact ⟨hlab.symm ▸ isInitial_intervalCat_hom_v₁_v₀⟩
    · obtain ⟨v, rfl⟩ := hf
      exact Or.inr (Or.inl ⟨v, rfl⟩)
  · -- `E = intervalSharpOver`
    have : Mono (pointOneIncl intervalSharpOver (Or.inr rfl)).left.hom := by
      change Mono (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _)
      rw [Category.comp_id]; infer_instance
    refine isIso_coherentMarkedStraightening_cosieve_component idI intervalV₁
      (pointOneIncl intervalSharpOver (Or.inr rfl)) (fun n α hnot ↦ ?_) (fun f _ ↦ ?_)
    · have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 = 0 := by
        by_contra hne
        have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 = 1 := by
          rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom 0 with ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact (hne (Fin.ext (by simp [h]))).elim
          | 1, _ => exact Fin.ext (by simp)
        apply hnot
        refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), ?_⟩
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i
        have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom i := by
          rw [← h1]
          exact (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom.monotone (Fin.zero_le i)
        have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv α)).toOrderHom i = 1 :=
          le_antisymm (Fin.le_last _) hle
        exact congrArg Fin.val hi1.symm
      have hlab : straighteningLabel (α ≫ (Over.hom intervalSharpOver).hom) idI
          (stdSimplex.obj₀Equiv.symm 0) = intervalV₀ := by
        change vertex coherentRealization coherentRealizationObjectsIso
          ((α ≫ 𝟙 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = intervalV₀
        rw [Category.comp_id]
        congr 1
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i
        exact congrArg Fin.val ((stdSimplex_eval_zero α).trans h0)
      exact ⟨hlab.symm ▸ isInitial_intervalCat_hom_v₁_v₀⟩
    · rcases edge_of_stdSimplex_one f with rfl | ⟨v, rfl⟩
      · right; right
        have hlab : straighteningLabel (𝟙 (Δ[1] : SSet.{u}) ≫ (Over.hom intervalSharpOver).hom) idI
            (stdSimplex.obj₀Equiv.symm 0) = intervalV₀ := by
          change straighteningLabel (𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 _) idI
            (stdSimplex.obj₀Equiv.symm 0) = intervalV₀
          rw [Category.id_comp]; rfl
        exact ⟨hlab.symm ▸ isInitial_intervalCat_hom_v₁_v₀⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)

/-- A simplex `α : Δ[n] ⟶ Δ[1] ⊗ Δ[1]` whose 0-th vertex has first coordinate `1` factors through
`{1} × Δ[1]`. -/
private theorem factors_left_one_of_fst_zero_eq_one {n : ℕ}
    (α : (Δ[n] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ fst _ _))).toOrderHom 0 = 1) :
    SSet.yonedaEquiv α ∈
      (Subcomplex.range (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))).obj (op ⦋n⦌) := by
  refine ⟨⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
    SSet.yonedaEquiv (α ≫ snd _ _)⟩, ?_⟩
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i
    have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ fst _ _))).toOrderHom i := by
      rw [← h1]
      exact (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ fst _ _))).toOrderHom.monotone (Fin.zero_le i)
    have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ fst _ _))).toOrderHom i = 1 :=
      le_antisymm (Fin.le_last _) hle
    exact congrArg Fin.val hi1.symm
  · rfl

private theorem isIso_component_exteriorProductMap {B B' : SmallSimplicialCategory.{u}}
    {F₁ F₂ : MarkedSimplicialPresheafDiagram B} {G₁ G₂ : MarkedSimplicialPresheafDiagram B'}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (x : B) (y : B')
    [IsIso (MarkedSimplicialPresheafDiagram.component f x)]
    [IsIso (MarkedSimplicialPresheafDiagram.component g y)] :
    IsIso (MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap f g) (x, y)) := by
  have h : MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap f g) (x, y) =
      MarkedSimplicialPresheafDiagram.component f x ⊗ₘ
        MarkedSimplicialPresheafDiagram.component g y := by
    apply MarkedSSet.hom_ext; rfl
  rw [h]
  infer_instance

private theorem isIso_pointOneProd_left_v₁_cosieve
    (m₁ m₂ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hc₁ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₁)
    (hc₂ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₂)
    (y' : intervalCat.{u}) :
    let E : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₁, hc₁⟩ (𝟙 _)
    let E' : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₂, hc₂⟩ (𝟙 _)
    let incl : pointOneOver.{u} ⟶ E :=
      Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₁, hc₁⟩).symm
        (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
        ((MarkedSSet.exteriorProduct E').map incl))
      (intervalV₁, y')) := by
  intro E E' incl
  let inclProd := (MarkedSSet.exteriorProduct E').map incl
  have : Mono inclProd.left.hom := mono_tensorHom_sset (stdSimplex.δ (0 : Fin 2)) (𝟙 _)
  refine isIso_coherentMarkedStraightening_cosieve_component (exteriorProductLabel idI idI)
    (intervalV₁, y') inclProd (fun n α hnot ↦ ?_) (fun f hf ↦ ?_)
  · have hfst0 : (stdSimplex.objEquiv (SSet.yonedaEquiv
        (α ≫ fst (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 0 := by
      by_contra hne
      have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv
          (α ≫ fst (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 1 := by
        rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv _)).toOrderHom 0 with ⟨k, hk⟩
        match k, hk with
        | 0, _ => exact (hne (Fin.ext (by simp [h]))).elim
        | 1, _ => exact Fin.ext (by simp)
      exact hnot (factors_left_one_of_fst_zero_eq_one α h1)
    have hlab1 : (straighteningLabel (α ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom)
        (exteriorProductLabel idI idI) (stdSimplex.obj₀Equiv.symm 0)).1 = intervalV₀ := by
      have hpi1 : (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₁ _ _) =
          coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁, Category.comp_id]
      change (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₁ _ _).obj _ = _
      rw [hpi1, vertex_map]
      congr 1
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i
      have hfst_eq : (α ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom) ≫
          fst (Δ[1] : SSet.{u}) Δ[1] = α ≫ fst (Δ[1] : SSet.{u}) Δ[1] := by
        rw [Category.assoc]
        have : ((MarkedSSet.exteriorProduct E').obj E).hom.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
            fst (Δ[1] : SSet.{u}) Δ[1] := by
          change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ fst _ _ = fst _ _
          rw [tensorHom_fst, Category.comp_id]
        rw [this]
      have h0' : (fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
          ((α ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) =
          (α ≫ fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hfst_eq]
      rw [h0']
      exact congrArg Fin.val ((stdSimplex_eval_zero (α ≫ fst (Δ[1] : SSet.{u}) Δ[1])).trans hfst0)
    exact ⟨isInitial_IProdI_hom_fst rfl hlab1⟩
  · by_cases h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 1
    · left
      have hf1 : f ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i
        have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom i := by
          rw [← h1]
          exact (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom.monotone (Fin.zero_le i)
        have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom i = 1 :=
          le_antisymm (Fin.le_last _) hle
        exact congrArg Fin.val hi1
      let g : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
        lift (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (f ≫ snd (Δ[1] : SSet.{u}) Δ[1])
      have hg_fst : g ≫ fst (Δ[0] : SSet.{u}) Δ[1] =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := lift_fst _ _
      have hg_snd : g ≫ snd (Δ[0] : SSet.{u}) Δ[1] = f ≫ snd (Δ[1] : SSet.{u}) Δ[1] := lift_snd _ _
      refine ⟨g, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change g ≫ fst (Δ[0] : SSet.{u}) Δ[1] ∈ (MarkedSSet.flat.obj (Δ[0] : SSet.{u})).marked
          rw [hg_fst]
          exact ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        · change g ≫ snd (Δ[0] : SSet.{u}) Δ[1] ∈ m₂
          rw [hg_snd]
          exact hf.2
      · apply CartesianMonoidalCategory.hom_ext
        · change g ≫ (stdSimplex.δ 0 ⊗ₘ 𝟙 _) ≫ fst _ _ = _
          rw [tensorHom_fst, ← Category.assoc, hg_fst]
          exact hf1.symm
        · change g ≫ (stdSimplex.δ 0 ⊗ₘ 𝟙 _) ≫ snd _ _ = _
          rw [tensorHom_snd, ← Category.assoc, hg_snd, Category.comp_id]
          rfl
    · right; right
      have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 0 := by
        rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 with ⟨k, hk⟩
        match k, hk with
        | 0, _ => rfl
        | 1, _ => exact (h1 (Fin.ext (by simp [h]))).elim
      have hlab1 : (straighteningLabel (f ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom)
          (exteriorProductLabel idI idI) (stdSimplex.obj₀Equiv.symm 0)).1 = intervalV₀ := by
        have hpi1 : (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₁ _ _) =
            coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) := by
          rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁, Category.comp_id]
        change (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₁ _ _).obj _ = _
        rw [hpi1, vertex_map]
        congr 1
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i
        have hfst_eq : (f ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom) ≫
            fst (Δ[1] : SSet.{u}) Δ[1] = f ≫ fst (Δ[1] : SSet.{u}) Δ[1] := by
          rw [Category.assoc]
          have : ((MarkedSSet.exteriorProduct E').obj E).hom.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
              fst (Δ[1] : SSet.{u}) Δ[1] := by
            change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ fst _ _ = fst _ _
            rw [tensorHom_fst, Category.comp_id]
          rw [this]
        have h0' : (fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
            ((f ≫ ((MarkedSSet.exteriorProduct E').obj E).hom.hom).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) =
            (f ≫ fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hfst_eq]
        rw [h0']
        exact congrArg Fin.val ((stdSimplex_eval_zero (f ≫ fst (Δ[1] : SSet.{u}) Δ[1])).trans h0)
      exact ⟨isInitial_IProdI_hom_fst rfl hlab1⟩

private theorem isIso_universal_edge_comparison_v₁_left_aux
    (m₁ m₂ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hc₁ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₁)
    (hc₂ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₂)
    (h1Iso : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI).map
        (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₁, hc₁⟩).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ MarkedSSetOver.mk ⟨Δ[1], m₁, hc₁⟩ (𝟙 _))) intervalV₁))
    (y' : intervalCat.{u}) :
    let E : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₁, hc₁⟩ (𝟙 _)
    let E' : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₂, hc₂⟩ (𝟙 _)
    IsIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI E E') (intervalV₁, y')) := by
  intro E E'
  let incl : pointOneOver.{u} ⟶ E :=
    Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₁, hc₁⟩).symm
      (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
  let inclProd : (MarkedSSet.exteriorProduct E').obj pointOneOver ⟶
      (MarkedSSet.exteriorProduct E').obj E :=
    (MarkedSSet.exteriorProduct E').map incl
  have hnat := coherentMarkedStraighteningProductComparison_natural_left idI idI incl E'
  have hnat_comp := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k (intervalV₁, y'))
    hnat
  rw [MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp] at hnat_comp
  have hPt : IsIso (coherentMarkedStraighteningProductComparison idI idI pointOneOver E') :=
    isIso_coherentMarkedStraighteningProductComparison_point_left idI idI (stdSimplex.δ (0 : Fin 2)) E'
  have h2 : IsIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI pointOneOver E') (intervalV₁, y')) := by
    have : IsIso (coherentMarkedStraighteningProductComparison idI idI pointOneOver E') := hPt
    exact (MarkedSimplicialPresheafDiagram.evaluateAt (B := II.{u}) (intervalV₁, y')).map_isIso _
  have hId : IsIso (MarkedSimplicialPresheafDiagram.component
      (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E')) y') := by
    rw [MarkedSimplicialPresheafDiagram.component_id]; infer_instance
  have h3 : IsIso (MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap
        ((coherentMarkedStraighteningFunctor idI).map incl)
        (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E'))) (intervalV₁, y')) := by
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI).map incl) intervalV₁) := h1Iso
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E')) y') := hId
    exact isIso_component_exteriorProductMap _ _ intervalV₁ y'
  have h4 : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inclProd)
      (intervalV₁, y')) :=
    isIso_pointOneProd_left_v₁_cosieve m₁ m₂ hc₁ hc₂ y'
  have hComp : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inclProd)
      (intervalV₁, y') ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') (intervalV₁, y')) :=
    hnat_comp.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h4 hComp

private theorem isIso_pointOneProd_right_p01_cosieve
    (m₁ m₂ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hc₁ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₁)
    (hc₂ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₂) :
    let E : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₁, hc₁⟩ (𝟙 _)
    let E' : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₂, hc₂⟩ (𝟙 _)
    let incl' : pointOneOver.{u} ⟶ E' :=
      Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₂, hc₂⟩).symm
        (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
        ((markedExteriorProductRightFunctor E).map incl')) p01) := by
  intro E E' incl'
  let inclProd' := (markedExteriorProductRightFunctor E).map incl'
  have : Mono inclProd'.left.hom := mono_tensorHom_sset (𝟙 _) (stdSimplex.δ (0 : Fin 2))
  refine isIso_coherentMarkedStraightening_cosieve_component (exteriorProductLabel idI idI)
    p01 inclProd' (fun n α hnot ↦ ?_) (fun f hf ↦ ?_)
  · have hsnd0 : (stdSimplex.objEquiv (SSet.yonedaEquiv
        (α ≫ snd (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 0 := by
      by_contra hne
      have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv
          (α ≫ snd (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 1 := by
        rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv _)).toOrderHom 0 with ⟨k, hk⟩
        match k, hk with
        | 0, _ => exact (hne (Fin.ext (by simp [h]))).elim
        | 1, _ => exact Fin.ext (by simp)
      apply hnot
      refine ⟨⟨SSet.yonedaEquiv (α ≫ fst _ _),
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)⟩, ?_⟩
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i
        have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ snd _ _))).toOrderHom i := by
          rw [← h1]
          exact (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ snd _ _))).toOrderHom.monotone (Fin.zero_le i)
        have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (α ≫ snd _ _))).toOrderHom i = 1 :=
          le_antisymm (Fin.le_last _) hle
        exact congrArg Fin.val hi1.symm
    have hlab2 : (straighteningLabel (α ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom)
        (exteriorProductLabel idI idI) (stdSimplex.obj₀Equiv.symm 0)).2 = intervalV₀ := by
      have hpi2 : (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₂ _ _) =
          coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂, Category.comp_id]
      change (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₂ _ _).obj _ = _
      rw [hpi2, vertex_map]
      congr 1
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i
      have hsnd_eq : (α ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom) ≫
          snd (Δ[1] : SSet.{u}) Δ[1] = α ≫ snd (Δ[1] : SSet.{u}) Δ[1] := by
        rw [Category.assoc]
        have : ((markedExteriorProductRightFunctor E).obj E').hom.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
            snd (Δ[1] : SSet.{u}) Δ[1] := by
          change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ snd _ _ = snd _ _
          rw [tensorHom_snd, Category.comp_id]
        rw [this]
      have h0' : (snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
          ((α ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) =
          (α ≫ snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hsnd_eq]
      rw [h0']
      exact congrArg Fin.val ((stdSimplex_eval_zero (α ≫ snd (Δ[1] : SSet.{u}) Δ[1])).trans hsnd0)
    exact ⟨isInitial_IProdI_hom_snd rfl hlab2⟩
  · by_cases h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 1
    · left
      have hf2 : f ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i
        have hle : (1 : Fin 2) ≤ (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom i := by
          rw [← h1]
          exact (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom.monotone (Fin.zero_le i)
        have hi1 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom i = 1 :=
          le_antisymm (Fin.le_last _) hle
        exact congrArg Fin.val hi1
      let g : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
        lift (f ≫ fst (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      have hg_fst : g ≫ fst (Δ[1] : SSet.{u}) Δ[0] = f ≫ fst (Δ[1] : SSet.{u}) Δ[1] := lift_fst _ _
      have hg_snd : g ≫ snd (Δ[1] : SSet.{u}) Δ[0] =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := lift_snd _ _
      refine ⟨g, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change g ≫ fst (Δ[1] : SSet.{u}) Δ[0] ∈ m₁
          rw [hg_fst]
          exact hf.1
        · change g ≫ snd (Δ[1] : SSet.{u}) Δ[0] ∈ (MarkedSSet.flat.obj (Δ[0] : SSet.{u})).marked
          rw [hg_snd]
          exact ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      · apply CartesianMonoidalCategory.hom_ext
        · change g ≫ (𝟙 _ ⊗ₘ stdSimplex.δ 0) ≫ fst _ _ = _
          rw [tensorHom_fst, ← Category.assoc, hg_fst, Category.comp_id]
          rfl
        · change g ≫ (𝟙 _ ⊗ₘ stdSimplex.δ 0) ≫ snd _ _ = _
          rw [tensorHom_snd, ← Category.assoc, hg_snd]
          exact hf2.symm
    · right; right
      have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 = 0 := by
        rcases h : (stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd (Δ[1] : SSet.{u}) Δ[1]))).toOrderHom 0 with ⟨k, hk⟩
        match k, hk with
        | 0, _ => rfl
        | 1, _ => exact (h1 (Fin.ext (by simp [h]))).elim
      have hlab2 : (straighteningLabel (f ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom)
          (exteriorProductLabel idI idI) (stdSimplex.obj₀Equiv.symm 0)).2 = intervalV₀ := by
        have hpi2 : (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₂ _ _) =
            coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) := by
          rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂, Category.comp_id]
        change (exteriorProductLabel idI idI ≫ SimplicialCategoryProduct.π₂ _ _).obj _ = _
        rw [hpi2, vertex_map]
        congr 1
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i
        have hsnd_eq : (f ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom) ≫
            snd (Δ[1] : SSet.{u}) Δ[1] = f ≫ snd (Δ[1] : SSet.{u}) Δ[1] := by
          rw [Category.assoc]
          have : ((markedExteriorProductRightFunctor E).obj E').hom.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
              snd (Δ[1] : SSet.{u}) Δ[1] := by
            change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ snd _ _ = snd _ _
            rw [tensorHom_snd, Category.comp_id]
          rw [this]
        have h0' : (snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
            ((f ≫ ((markedExteriorProductRightFunctor E).obj E').hom.hom).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) =
            (f ≫ snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hsnd_eq]
        rw [h0']
        exact congrArg Fin.val ((stdSimplex_eval_zero (f ≫ snd (Δ[1] : SSet.{u}) Δ[1])).trans h0)
      exact ⟨isInitial_IProdI_hom_snd rfl hlab2⟩

private theorem isIso_universal_edge_comparison_p01_aux
    (m₁ m₂ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hc₁ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₁)
    (hc₂ : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const x ∈ m₂)
    (h2Iso : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI).map
        (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₂, hc₂⟩).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ MarkedSSetOver.mk ⟨Δ[1], m₂, hc₂⟩ (𝟙 _))) intervalV₁)) :
    let E : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₁, hc₁⟩ (𝟙 _)
    let E' : MarkedSSetOver (Δ[1] : SSet.{u}) := MarkedSSetOver.mk ⟨Δ[1], m₂, hc₂⟩ (𝟙 _)
    IsIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI E E') p01) := by
  intro E E'
  let incl' : pointOneOver.{u} ⟶ E' :=
    Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) ⟨Δ[1], m₂, hc₂⟩).symm
      (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
  let inclProd' : (markedExteriorProductRightFunctor E).obj pointOneOver ⟶
      (markedExteriorProductRightFunctor E).obj E' :=
    (markedExteriorProductRightFunctor E).map incl'
  have hnat := coherentMarkedStraighteningProductComparison_natural_right idI idI E incl'
  have hnat_comp := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k p01) hnat
  rw [MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp] at hnat_comp
  have : IsIso (coherentMarkedStraighteningProductComparison idI idI E pointOneOver) :=
    isIso_coherentMarkedStraighteningProductComparison_point_right idI idI E (stdSimplex.δ (0 : Fin 2))
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI E pointOneOver) p01) :=
    (MarkedSimplicialPresheafDiagram.evaluateAt p01).map_isIso
      (coherentMarkedStraighteningProductComparison idI idI E pointOneOver)
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E)) intervalV₀) := by
    rw [MarkedSimplicialPresheafDiagram.component_id]; infer_instance
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E))
        ((coherentMarkedStraighteningFunctor idI).map incl')) p01) :=
    isIso_component_exteriorProductMap (𝟙 ((coherentMarkedStraighteningFunctor idI).obj E)) _
      intervalV₀ intervalV₁
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inclProd') p01) :=
    isIso_pointOneProd_right_p01_cosieve m₁ m₂ hc₁ hc₂
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inclProd') p01 ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') p01) := by
    change IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
          (markedExteriorProductMapRight E incl')) p01 ≫
        MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison idI idI E E') p01)
    rw [hnat_comp]; infer_instance
  exact IsIso.of_isIso_comp_left
    (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inclProd') p01) _

/-- The universal edge-edge comparison over `I × I` is an isomorphism at `(v₁, v₁)`, `(v₀, v₁)`,
and `(v₁, v₀)`. -/
theorem isIso_universal_edge_comparison_other_corners
    (E E' : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver)
    (hE' : E' = intervalFlatOver ∨ E' = intervalSharpOver) :
    IsIso (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') p11) ∧
    IsIso (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') p01) ∧
    IsIso (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') p10) := by
  have hFlat := isIso_pointOneIncl_v₁ intervalFlatOver.{u} (Or.inl rfl)
  have hSharp := isIso_pointOneIncl_v₁ intervalSharpOver.{u} (Or.inr rfl)
  have hFlat' : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI).map
        (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) (MarkedSSet.flat.obj Δ[1])).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ intervalFlatOver)) intervalV₁) := by
    have heq : (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) (MarkedSSet.flat.obj Δ[1])).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ intervalFlatOver) = pointOneIncl intervalFlatOver (Or.inl rfl) :=
      Over.OverMorphism.ext (MarkedSSet.hom_ext (Category.comp_id _).symm)
    rw [heq]; exact hFlat
  have hSharp' : IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI).map
        (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) (MarkedSSet.sharp.obj Δ[1])).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ intervalSharpOver)) intervalV₁) := by
    have heq : (Over.homMk ((MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u}) (MarkedSSet.sharp.obj Δ[1])).symm
          (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _)) :
          pointOneOver.{u} ⟶ intervalSharpOver) = pointOneIncl intervalSharpOver (Or.inr rfl) :=
      Over.OverMorphism.ext (MarkedSSet.hom_ext (Category.comp_id _).symm)
    rw [heq]; exact hSharp
  rcases hE with rfl | rfl <;> rcases hE' with rfl | rfl
  · exact ⟨isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hFlat' intervalV₁,
      isIso_universal_edge_comparison_p01_aux _ _ _ _ hFlat',
      isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hFlat' intervalV₀⟩
  · exact ⟨isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hFlat' intervalV₁,
      isIso_universal_edge_comparison_p01_aux _ _ _ _ hSharp',
      isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hFlat' intervalV₀⟩
  · exact ⟨isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hSharp' intervalV₁,
      isIso_universal_edge_comparison_p01_aux _ _ _ _ hFlat',
      isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hSharp' intervalV₀⟩
  · exact ⟨isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hSharp' intervalV₁,
      isIso_universal_edge_comparison_p01_aux _ _ _ _ hSharp',
      isIso_universal_edge_comparison_v₁_left_aux _ _ _ _ hSharp' intervalV₀⟩

private theorem homMap_eComp {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y z : C} {x' y' z' : D} (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z') :
    eComp SSet.{u} x y z ≫ homMap F hx hz =
      (homMap F hx hy ⊗ₘ homMap F hy hz) ≫ eComp SSet.{u} x' y' z' := by
  subst hx; subst hy; subst hz
  simp [homMap]

private theorem hornConeOrdinalIso0_inv_apex :
    (hornConeOrdinalIso.{u} 0).inv.obj (triangleOrdinalVertex 2) =
      coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI :=
  hornConeOrdinalIso_inv_apex

set_option backward.isDefEq.respectTransparency false in
/-- The action map `St⁺_{idI}(E)(v₁) ⟶ St⁺_{idI}(E)(v₀)` corresponds under
`intervalStraighteningV₀ObjIso` to vertex `1` (`stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`). -/
private theorem intervalStraightening_action_eq_deltaZero :
    let P := coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI
    let h01 := isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)
    let h1 := isTerminal_intervalStraightening_v₁.{u}
    lift (h01.from Δ[0]) (h1.from Δ[0]) ≫ P.action intervalV₀ intervalV₁ =
      stdSimplex.δ (0 : Fin 2) ≫ intervalStraighteningV₀ObjIso.{u}.hom := by
  intro P h01 h1
  let F := (hornConeOrdinalIso.{u} 0).hom
  have h0 : F.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
      triangleOrdinalVertex 0 := by
    rw [← hornConeOrdinalIso0_inv_0]
    exact congrArg (fun k : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
      k.obj (triangleOrdinalVertex 0)) (hornConeOrdinalIso 0).inv_hom_id
  have h1' : F.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₁) =
      triangleOrdinalVertex 1 := by
    rw [← hornConeOrdinalIso0_inv_1]
    exact congrArg (fun k : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
      k.obj (triangleOrdinalVertex 1)) (hornConeOrdinalIso 0).inv_hom_id
  have h2 : F.obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) =
      triangleOrdinalVertex 2 := by
    rw [← hornConeOrdinalIso0_inv_apex]
    exact congrArg (fun k : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ ↦
      k.obj (triangleOrdinalVertex 2)) (hornConeOrdinalIso 0).inv_hom_id
  have hIsoHom : IsIso (homMap F h0 h2) := by
    have hcomp1 := homMap_comp (F := (hornConeOrdinalIso.{u} 0).hom)
      (G := (hornConeOrdinalIso.{u} 0).inv)
      (H := 𝟙 (coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI)) (hornConeOrdinalIso 0).hom_inv_id
      h0 h2 hornConeOrdinalIso0_inv_0 hornConeOrdinalIso0_inv_apex rfl rfl
    have hcomp2 := homMap_comp (F := (hornConeOrdinalIso.{u} 0).inv)
      (G := (hornConeOrdinalIso.{u} 0).hom)
      (H := 𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌)) (hornConeOrdinalIso 0).inv_hom_id
      hornConeOrdinalIso0_inv_0 hornConeOrdinalIso0_inv_apex h0 h2 rfl rfl
    exact ⟨⟨homMap (hornConeOrdinalIso.{u} 0).inv hornConeOrdinalIso0_inv_0 hornConeOrdinalIso0_inv_apex,
      hcomp1.trans (by simp [homMap]; rfl), hcomp2.trans (by simp [homMap]; rfl)⟩⟩
  apply (cancel_mono (homMap F h0 h2)).1
  have hR : (stdSimplex.δ (0 : Fin 2) ≫ intervalStraighteningV₀ObjIso.{u}.hom) ≫ homMap F h0 h2 =
      thickeningVertexOfPath
        ((thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (ULift.up_le.mpr (by decide)) :
            triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1) ≫
          (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (ULift.up_le.mpr (by decide)) :
            triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) := by
    rw [Category.assoc]
    have hinv : intervalStraighteningV₀ObjIso.{u}.hom ≫ homMap F h0 h2 =
        thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
          (z := triangleOrdinalVertex 2) (ULift.up_le.mpr (by decide)) (ULift.up_le.mpr (by decide)) := by
      change (thickeningTriangleEdge _ _ ≫ homMap (hornConeOrdinalIso.{u} 0).inv
        hornConeOrdinalIso0_inv_0 hornConeOrdinalIso0_inv_apex) ≫ homMap F h0 h2 = _
      rw [Category.assoc]
      have h := homMap_comp (F := (hornConeOrdinalIso.{u} 0).inv)
        (G := F) (H := 𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌)) (hornConeOrdinalIso 0).inv_hom_id
        hornConeOrdinalIso0_inv_0 hornConeOrdinalIso0_inv_apex h0 h2 rfl rfl
      rw [h]
      simp [homMap]; rfl
    rw [hinv, thickeningTriangleEdge_target]
  have hL : (lift (h01.from Δ[0]) (h1.from Δ[0]) ≫ P.action intervalV₀ intervalV₁) ≫ homMap F h0 h2 =
      thickeningVertexOfPath
        ((thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (ULift.up_le.mpr (by decide)) :
            triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1) ≫
          (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (ULift.up_le.mpr (by decide)) :
            triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) := by
    have hmc : eComp SSet.{u} _ _ _ ≫ homMap F h0 h2 =
        (homMap F h0 h1' ⊗ₘ homMap F h1' h2) ≫
          eComp SSet.{u} (triangleOrdinalVertex 0) (triangleOrdinalVertex 1)
            (triangleOrdinalVertex 2) :=
      homMap_eComp F h0 h1' h2
    have : Unique (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 1) :=
      uniquePathOfAdjacent (ULift.up_le.mpr (by decide) : (⟨0⟩ : ULift.{u} (Fin 3)) ≤ ⟨1⟩)
        fun ⟨z⟩ h_a h_b ↦ by
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h_b (by decide)
    have : Unique (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2) :=
      uniquePathOfAdjacent (ULift.up_le.mpr (by decide) : (⟨1⟩ : ULift.{u} (Fin 3)) ≤ ⟨2⟩)
        fun ⟨z⟩ h_a h_b ↦ by
          fin_cases z
          · exact absurd h_a (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
    have : Quiver.IsThin (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 1) :=
      inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
    have : Quiver.IsThin (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2) :=
      inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
    have hT01 : IsTerminal (triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 1) :=
      isTerminal_nerve_of_unique
    have hT12 : IsTerminal (triangleOrdinalVertex.{u} 1 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) :=
      isTerminal_nerve_of_unique
    have hPact : P.action intervalV₀ intervalV₁ =
        (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).map intervalV₀ intervalV₁ ▷ _ ≫
          eComp SSet.{u} _ _ _ :=
      enrichedHomPresheaf_action (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI)
        (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) intervalV₀ intervalV₁
    have hstep1 :
        lift (h01.from Δ[0]) (h1.from Δ[0]) ≫
          ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).map intervalV₀ intervalV₁ ▷ _) ≫
          (homMap F h0 h1' ⊗ₘ homMap F h1' h2) =
        lift
          (thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩
            (ULift.up_le.mpr (by decide)) : triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1))
          (thickeningVertexOfPath (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩
            (ULift.up_le.mpr (by decide)) : triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hT01.hom_ext _ _
      · exact hT12.hom_ext _ _
    calc (lift (h01.from Δ[0]) (h1.from Δ[0]) ≫ P.action intervalV₀ intervalV₁) ≫ homMap F h0 h2
        = (lift (h01.from Δ[0]) (h1.from Δ[0]) ≫
            ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).map intervalV₀ intervalV₁ ▷ _) ≫
            (homMap F h0 h1' ⊗ₘ homMap F h1' h2)) ≫
            eComp SSet.{u} (triangleOrdinalVertex 0) (triangleOrdinalVertex 1)
              (triangleOrdinalVertex 2) := by
          rw [hPact, Category.assoc, Category.assoc, hmc]; simp only [Category.assoc]; rfl
      _ = lift
            (thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩
              (ULift.up_le.mpr (by decide)) : triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1))
            (thickeningVertexOfPath (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩
              (ULift.up_le.mpr (by decide)) : triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2)) ≫
            eComp SSet.{u} (triangleOrdinalVertex 0) (triangleOrdinalVertex 1)
              (triangleOrdinalVertex 2) := congrArg (· ≫ _) hstep1
      _ = _ := thickeningVertexOfPath_comp _ _
  exact hL.trans hR.symm

set_option backward.isDefEq.respectTransparency false in
private theorem cornerAction_exteriorProduct_hom
    (F₁ F₂ : MarkedSimplicialPresheafDiagram intervalCat.{u})
    {u v : II.{u}} (hT : IsTerminal (u ⟶[SSet.{u}] v))
    (h1 : IsTerminal (u.1 ⟶[SSet.{u}] v.1)) (h2 : IsTerminal (u.2 ⟶[SSet.{u}] v.2))
    {A : SSet.{u}} (g₁ : A ⟶ (F₁.value v.1).obj) (g₂ : A ⟶ (F₂.value v.2).obj) :
    lift g₁ g₂ ≫ (cornerAction (F₁.exteriorProduct F₂) hT).hom =
      lift
        (lift (h1.from A) g₁ ≫ F₁.diagram.presheaf.action u.1 v.1)
        (lift (h2.from A) g₂ ≫ F₂.diagram.presheaf.action u.2 v.2) := by
  dsimp only [cornerAction, MarkedSimplicialPresheafDiagram.exteriorProduct,
    MarkedSimplicialPresheafDiagram.value]
  rw [SimplicialPresheaf.exteriorProduct_action]
  dsimp only [SimplicialPresheaf.exteriorProduct, SimplicialPresheaf.value]
  have hW : (λ_ (F₁.diagram.presheaf.value v.1 ⊗ F₂.diagram.presheaf.value v.2)).inv ≫
      (hT.from (𝟙_ SSet.{u}) ▷ (F₁.diagram.presheaf.value v.1 ⊗ F₂.diagram.presheaf.value v.2)) ≫
      snd (u ⟶[SSet.{u}] v) (F₁.diagram.presheaf.value v.1 ⊗ F₂.diagram.presheaf.value v.2) =
      𝟙 _ := by
    rw [whiskerRight_snd, leftUnitor_inv_snd]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, Category.assoc, Category.assoc, lift_fst,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact h1.hom_ext _ _
    · rw [lift_snd, Category.assoc, Category.assoc, Category.assoc, tensorHom_snd]
      exact (congrArg (fun k ↦ lift g₁ g₂ ≫ k ≫ fst _ _) hW).trans
        ((congrArg (lift g₁ g₂ ≫ ·) (Category.id_comp _)).trans (lift_fst g₁ g₂))
  · rw [lift_snd, Category.assoc, Category.assoc, Category.assoc, lift_snd,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact h2.hom_ext _ _
    · rw [lift_snd, Category.assoc, Category.assoc, Category.assoc, tensorHom_snd]
      exact (congrArg (fun k ↦ lift g₁ g₂ ≫ k ≫ snd _ _) hW).trans
        ((congrArg (lift g₁ g₂ ≫ ·) (Category.id_comp _)).trans (lift_snd g₁ g₂))

private theorem cofibrations_latchingComponentMap_of_diagram
    (F F' : MarkedSimplicialPresheafDiagram intervalCat.{u})
    (hF : F.diagram = ⟨coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI⟩)
    (hF' : F'.diagram = ⟨coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI⟩) :
    MarkedSSet.cofibrations (latchingComponentMap (F.exteriorProduct F')) := by
  rcases F with ⟨dF, mF, cF, aF⟩
  rcases F' with ⟨dF', mF', cF', aF'⟩
  dsimp only at hF hF'
  subst hF; subst hF'
  let P := coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI
  let F1 : MarkedSimplicialPresheafDiagram intervalCat.{u} := ⟨⟨P⟩, mF, cF, aF⟩
  let F2 : MarkedSimplicialPresheafDiagram intervalCat.{u} := ⟨⟨P⟩, mF', cF', aF'⟩
  let Y := F1.exteriorProduct F2
  rw [MarkedSSet.cofibrations_iff]
  let h1 := isTerminal_intervalStraightening_v₁.{u}
  let eUnit0 : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    (isTerminalTensorUnit (C := SSet.{u})).uniqueUpToIso stdSimplex.isTerminalObj₀
  let e11 : (Δ[0] : SSet.{u}) ≅ Y.diagram.presheaf.value p11 :=
    (isTerminal_tensor h1 h1).uniqueUpToIso stdSimplex.isTerminalObj₀ |>.symm
  let e01 : (Δ[1] : SSet.{u}) ≅ Y.diagram.presheaf.value p01 :=
    (ρ_ (Δ[1] : SSet.{u})).symm ≪≫
      ((intervalStraighteningV₀ObjIso.{u}) ⊗ᵢ (h1.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))).symm)
  let e10 : (Δ[1] : SSet.{u}) ≅ Y.diagram.presheaf.value p10 :=
    (λ_ (Δ[1] : SSet.{u})).symm ≪≫
      ((h1.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))).symm ⊗ᵢ (intervalStraighteningV₀ObjIso.{u}))
  let e00 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ Y.diagram.presheaf.value p00 :=
    intervalStraighteningV₀ObjIso.{u} ⊗ᵢ intervalStraighteningV₀ObjIso.{u}
  let U₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 2))
  let U₂ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))
  let U₀ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range (lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)))
  have hU₀_eq : U₁ ⊓ U₂ = U₀ := by
    apply le_antisymm
    · intro d x ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      let σ : (Δ[d.unop.len] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := SSet.yonedaEquiv.symm x
      have hσ1 : σ = SSet.yonedaEquiv.symm y₁ ≫ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy₁]
      have hσ2 : σ = SSet.yonedaEquiv.symm y₂ ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy₂]
      have hfac : σ = stdSimplex.isTerminalObj₀.from Δ[d.unop.len] ≫
          lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [hσ2, Category.assoc, tensorHom_fst, ← Category.assoc,
            Category.assoc (stdSimplex.isTerminalObj₀.from _), lift_fst]
          exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [hσ1, Category.assoc, tensorHom_snd, ← Category.assoc,
            Category.assoc (stdSimplex.isTerminalObj₀.from _), lift_snd]
          exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine ⟨SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[d.unop.len]), ?_⟩
      have := congrArg SSet.yonedaEquiv hfac
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at this
      exact this.symm
    · refine le_inf ?_ ?_
      · have h1 : lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) =
            lift (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[0] : SSet.{u})) ≫
              (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rintro d _ ⟨y, rfl⟩
        refine ⟨(lift (stdSimplex.δ (0 : Fin 2)) (𝟙 (Δ[0] : SSet.{u}))).app d y, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← h1]
      · have h2 : lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) =
            lift (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ (0 : Fin 2)) ≫
              (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rintro d _ ⟨y, rfl⟩
        refine ⟨(lift (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ (0 : Fin 2))).app d y, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← h2]
  -- Now `(latchingDiag Y).value p00` IS literally `pushout a01 a10` in `MarkedSSet`, preserved by `MarkedSSet.forget`!
  let a01 := cornerAction Y (isTerminal_IProdI_hom p01 p11 (Or.inl rfl) (Or.inr rfl))
  let a10 := cornerAction Y (isTerminal_IProdI_hom p10 p11 (Or.inr rfl) (Or.inl rfl))
  let b01 := cornerAction Y (isTerminal_IProdI_hom p00 p01 (Or.inl rfl) (Or.inr rfl))
  let b10 := cornerAction Y (isTerminal_IProdI_hom p00 p10 (Or.inl rfl) (Or.inl rfl))
  have hpoY_sset : IsPushout a01.hom a10.hom (pushout.inl a01 a10).hom (pushout.inr a01 a10).hom :=
    (IsPushout.of_hasPushout a01 a10).map MarkedSSet.forget
  have hU_po : IsPushout (Subcomplex.homOfLE (by rw [← hU₀_eq]; exact inf_le_left : U₀ ≤ U₁))
      (Subcomplex.homOfLE (by rw [← hU₀_eq]; exact inf_le_right : U₀ ≤ U₂))
      (Subcomplex.homOfLE (le_sup_left : U₁ ≤ U₁ ⊔ U₂))
      (Subcomplex.homOfLE (le_sup_right : U₂ ≤ U₁ ⊔ U₂)) :=
    Subcomplex.BicartSq.isPushout ⟨rfl, hU₀_eq⟩
  have : Mono (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 2)) := mono_tensorHom_sset _ _
  have : Mono (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := mono_tensorHom_sset _ _
  have : Mono (lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2))) := by
    have : lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) =
        (ρ_ (Δ[0] : SSet.{u})).inv ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ (eUnit0.hom ≫ stdSimplex.δ (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [lift_snd, tensorHom_snd, Category.assoc]
        have htriv : ((ρ_ (Δ[0] : SSet.{u})).inv ≫ snd (Δ[0] : SSet.{u}) (𝟙_ SSet.{u})) ≫ eUnit0.hom =
            𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc (ρ_ Δ[0]).inv, ← Category.assoc _ eUnit0.hom, htriv, Category.id_comp]
    rw [this]
    have : Mono (eUnit0.hom ≫ stdSimplex.δ (0 : Fin 2)) := mono_comp _ _
    have : Mono (stdSimplex.δ (0 : Fin 2) ⊗ₘ (eUnit0.hom ≫ stdSimplex.δ (0 : Fin 2))) :=
      mono_tensorHom_sset _ _
    exact mono_comp _ _
  let isoU₀ : (Δ[0] : SSet.{u}) ≅ U₀.toSSet := asIso (Subcomplex.toRange _)
  let isoU₁ : (Δ[1] : SSet.{u}) ≅ U₁.toSSet :=
    (ρ_ (Δ[1] : SSet.{u})).symm ≪≫
      ((Iso.refl (Δ[1] : SSet.{u})) ⊗ᵢ eUnit0) ≪≫
      asIso (Subcomplex.toRange _)
  let isoU₂ : (Δ[1] : SSet.{u}) ≅ U₂.toSSet :=
    (λ_ (Δ[1] : SSet.{u})).symm ≪≫
      (eUnit0 ⊗ᵢ (Iso.refl (Δ[1] : SSet.{u}))) ≪≫
      asIso (Subcomplex.toRange _)
  let k0 : U₀.toSSet ≅ Y.diagram.presheaf.value p11 := isoU₀.symm ≪≫ e11
  let k1 : U₁.toSSet ≅ Y.diagram.presheaf.value p01 := isoU₁.symm ≪≫ e01
  let k2 : U₂.toSSet ≅ Y.diagram.presheaf.value p10 := isoU₂.symm ≪≫ e10
  have hAct00 : ∀ {A : SSet.{u}} (g : A ⟶ (Δ[1] : SSet.{u}))
      (h00 : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] intervalV₀.{u})),
      lift (h00.from A) (g ≫ intervalStraighteningV₀ObjIso.{u}.hom) ≫
        P.action intervalV₀ intervalV₀ = g ≫ intervalStraighteningV₀ObjIso.{u}.hom := by
    intro A g h00
    have h00_id : h00.from A = toUnit A ≫ eId SSet.{u} intervalV₀ := h00.hom_ext _ _
    rw [h00_id]
    have hfac : lift (toUnit A ≫ eId SSet.{u} intervalV₀)
        (g ≫ intervalStraighteningV₀ObjIso.{u}.hom) =
        (g ≫ intervalStraighteningV₀ObjIso.{u}.hom) ≫ (λ_ _).inv ≫
          (eId SSet.{u} intervalV₀ ▷ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
          ← Category.assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ eId SSet.{u} intervalV₀) (isTerminalTensorUnit.hom_ext _ _)
      · simp
    rw [hfac, Category.assoc, Category.assoc]
    exact (congrArg ((g ≫ intervalStraighteningV₀ObjIso.{u}.hom) ≫ ·) (P.action_id intervalV₀)).trans
      (Category.comp_id _)
  have hAct01 : ∀ {A : SSet.{u}} (t : A ⟶ P.value intervalV₁),
      lift ((isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from A) t ≫
        P.action intervalV₀ intervalV₁ =
        stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2) ≫
          intervalStraighteningV₀ObjIso.{u}.hom := by
    intro A t
    let h01 := isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)
    have hfac : lift (h01.from A) t =
        stdSimplex.isTerminalObj₀.from A ≫ lift (h01.from Δ[0]) (h1.from Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact h01.hom_ext _ _
      · exact h1.hom_ext _ _
    rw [hfac, Category.assoc]
    exact congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) intervalStraightening_action_eq_deltaZero.{u}
  have h1_leg : k1.hom ≫ b01.hom = U₁.ι ≫ e00.hom := by
    apply (cancel_epi isoU₁.hom).1
    dsimp only [k1, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
    have hU1 : isoU₁.hom ≫ U₁.ι =
        (ρ_ Δ[1]).inv ≫ (𝟙 Δ[1] ⊗ₘ (eUnit0.hom ≫ stdSimplex.δ (0 : Fin 2))) := by
      dsimp only [isoU₁, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, asIso_hom, Subcomplex.toRange_ι,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rw [← Category.assoc, hU1, Category.assoc]
    have he01 : e01.hom = lift (𝟙 Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom)
        (toUnit Δ[1] ≫ (h1.uniqueUpToIso isTerminalTensorUnit).inv) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.id_comp]; simp [e01]
      · exact h1.hom_ext _ _
    rw [he01]
    have hL := cornerAction_exteriorProduct_hom F1 F2
      (isTerminal_IProdI_hom p00 p01 (Or.inl rfl) (Or.inr rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl))
      (𝟙 Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom)
      (toUnit Δ[1] ≫ (h1.uniqueUpToIso isTerminalTensorUnit).inv)
    refine hL.trans ?_
    rw [hAct00, hAct01]
    apply CartesianMonoidalCategory.hom_ext
    · simp [e00]
    · simp only [lift_snd, e00, tensorIso_hom, tensorHom_snd, Category.assoc]
      have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫ snd (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) ≫ eUnit0.hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0]
      simp only [tensorHom_snd_assoc, Category.assoc]
  have h2_leg : k2.hom ≫ b10.hom = U₂.ι ≫ e00.hom := by
    apply (cancel_epi isoU₂.hom).1
    dsimp only [k2, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
    have hU2 : isoU₂.hom ≫ U₂.ι =
        (λ_ Δ[1]).inv ≫ ((eUnit0.hom ≫ stdSimplex.δ (0 : Fin 2)) ⊗ₘ 𝟙 Δ[1]) := by
      dsimp only [isoU₂, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, asIso_hom, Subcomplex.toRange_ι,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rw [← Category.assoc, hU2, Category.assoc]
    have he10 : e10.hom = lift
        (toUnit Δ[1] ≫ (h1.uniqueUpToIso isTerminalTensorUnit).inv)
        (𝟙 Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact h1.hom_ext _ _
      · rw [lift_snd, Category.id_comp]; simp [e10]
    rw [he10]
    have hL := cornerAction_exteriorProduct_hom F1 F2
      (isTerminal_IProdI_hom p00 p10 (Or.inl rfl) (Or.inl rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl))
      (toUnit Δ[1] ≫ (h1.uniqueUpToIso isTerminalTensorUnit).inv)
      (𝟙 Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom)
    refine hL.trans ?_
    rw [hAct00, hAct01]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, e00, tensorIso_hom, tensorHom_fst, Category.assoc]
      have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ eUnit0.hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0]
      simp only [tensorHom_fst_assoc, Category.assoc]
    · simp [e00]
  have hMono1 : Mono b01.hom := by
    have : b01.hom = k1.inv ≫ U₁.ι ≫ e00.hom := by rw [← h1_leg, Iso.inv_hom_id_assoc]
    rw [this]; exact mono_comp _ _
  have hMono2 : Mono b10.hom := by
    have : b10.hom = k2.inv ≫ U₂.ι ≫ e00.hom := by rw [← h2_leg, Iso.inv_hom_id_assoc]
    rw [this]; exact mono_comp _ _
  have h0_leg : k0.hom ≫ a01.hom ≫ b01.hom = U₀.ι ≫ e00.hom := by
    have hcomp : a01.hom ≫ b01.hom =
        (cornerAction Y (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).hom :=
      congrArg MarkedSSet.Hom.hom (cornerAction_comp Y _ _ _)
    rw [hcomp]
    apply (cancel_epi isoU₀.hom).1
    dsimp only [k0, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, asIso_hom, Subcomplex.toRange_ι]
    have he11 : e11.hom = lift (h1.from Δ[0]) (h1.from Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext <;> exact h1.hom_ext _ _
    rw [he11]
    have hL := cornerAction_exteriorProduct_hom F1 F2
      (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl))
      (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl))
      (h1.from Δ[0]) (h1.from Δ[0])
    refine hL.trans ?_
    rw [intervalStraightening_action_eq_deltaZero]
    apply CartesianMonoidalCategory.hom_ext <;> simp [e00]
  have hsq1 : Subcomplex.homOfLE (by rw [← hU₀_eq]; exact inf_le_left : U₀ ≤ U₁) ≫ k1.hom =
      k0.hom ≫ a01.hom := by
    apply (cancel_mono b01.hom).1
    rw [Category.assoc, h1_leg, ← Category.assoc, Subcomplex.homOfLE_ι, Category.assoc, h0_leg]
  have hsq2 : Subcomplex.homOfLE (by rw [← hU₀_eq]; exact inf_le_right : U₀ ≤ U₂) ≫ k2.hom =
      k0.hom ≫ a10.hom := by
    apply (cancel_mono b10.hom).1
    rw [Category.assoc, h2_leg, ← Category.assoc, Subcomplex.homOfLE_ι, Category.assoc]
    have hw : a10.hom ≫ b10.hom = a01.hom ≫ b01.hom :=
      congrArg MarkedSSet.Hom.hom ((cornerAction_comp Y _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).trans
        (cornerAction_comp Y _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).symm)
    rw [hw, h0_leg]
  -- Build the comparison iso `eU : (U₁ ⊔ U₂).toSSet ≅ (pushout a01 a10).obj` directly from `hU_po` and `hpoY_sset`!
  let eU : (U₁ ⊔ U₂).toSSet ≅ (pushout a01 a10).obj :=
    { hom := hU_po.desc (k1.hom ≫ (pushout.inl a01 a10).hom) (k2.hom ≫ (pushout.inr a01 a10).hom)
        (by rw [← Category.assoc, hsq1, Category.assoc, hpoY_sset.w, ← Category.assoc, ← hsq2,
          Category.assoc])
      inv := hpoY_sset.desc (k1.inv ≫ Subcomplex.homOfLE le_sup_left)
        (k2.inv ≫ Subcomplex.homOfLE le_sup_right)
        (by
          apply (cancel_epi k0.hom).1
          rw [← Category.assoc, ← hsq1, Category.assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc, ← hsq2, Category.assoc, Iso.hom_inv_id_assoc]
          exact hU_po.w)
      hom_inv_id := by
        apply hU_po.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hU_po.inl_desc, Category.assoc,
            hpoY_sset.inl_desc, Iso.hom_inv_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hU_po.inr_desc, Category.assoc,
            hpoY_sset.inr_desc, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply hpoY_sset.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hpoY_sset.inl_desc, Category.assoc,
            hU_po.inl_desc, Iso.inv_hom_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hpoY_sset.inr_desc, Category.assoc,
            hU_po.inr_desc, Iso.inv_hom_id_assoc] }
  have hval : (latchingDiag Y).value p00 = pushout a01 a10 := by
    rw [latchingDiag, diagramOnII_value, cornerIdx_p00]; rfl
  have hdesc_eq : (pushout.desc b01 b10
      ((cornerAction_comp Y _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).trans
        (cornerAction_comp Y _ _ (isTerminal_IProdI_hom p00 p11 (Or.inl rfl) (Or.inr rfl))).symm)).hom =
      eU.inv ≫ (U₁ ⊔ U₂).ι ≫ e00.hom := by
    apply (Iso.cancel_iso_hom_left eU _ _).1
    rw [Iso.hom_inv_id_assoc]
    apply hU_po.hom_ext
    · rw [← Category.assoc, hU_po.inl_desc, Category.assoc, ← MarkedSSet.comp_hom, pushout.inl_desc,
        ← Category.assoc, Subcomplex.homOfLE_ι]
      exact h1_leg
    · rw [← Category.assoc, hU_po.inr_desc, Category.assoc, ← MarkedSSet.comp_hom, pushout.inr_desc,
        ← Category.assoc, Subcomplex.homOfLE_ι]
      exact h2_leg
  have heq : (latchingComponentMap Y).hom =
      (eqToHom hval).hom ≫ eU.inv ≫ (U₁ ⊔ U₂).ι ≫ e00.hom := by
    dsimp only [latchingComponentMap]
    rw [MarkedSSet.comp_hom, hdesc_eq]
  rw [heq, markedSSet_eqToHom_hom]
  have : Mono ((U₁ ⊔ U₂).ι ≫ e00.hom) := mono_comp _ _
  have : IsIso eU.inv := Iso.isIso_inv eU
  have : Mono (eU.inv ≫ (U₁ ⊔ U₂).ι ≫ e00.hom) := mono_comp _ _
  exact mono_comp _ _

/-- For `Y = St⁺_{idI}(E) ⊠ St⁺_{idI}(E')`, the latching map `Y_U(v₀, v₀) ⟶ Y(v₀, v₀)` is a
cofibration (`Mono`), because it identifies with `Δ[1] × {1} ∪ {1} × Δ[1] ↪ Δ[1] × Δ[1]`. -/
theorem cofibrations_latchingComponentMap_interval
    (E E' : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver)
    (hE' : E' = intervalFlatOver ∨ E' = intervalSharpOver) :
    MarkedSSet.cofibrations (latchingComponentMap
      (((coherentMarkedStraighteningFunctor idI).obj E).exteriorProduct
        ((coherentMarkedStraighteningFunctor idI).obj E'))) :=
  cofibrations_latchingComponentMap_of_diagram _ _
    (by rcases hE with rfl | rfl <;> rfl)
    (by rcases hE' with rfl | rfl <;> rfl)

/-- **Target-change reduction for edge-edge cases**: for `E, E' ∈ {intervalFlatOver,
intervalSharpOver}`, if the universal comparison `s₀` over `I × I` is an
`absoluteCartesianEquivalences` at `(v₀, v₀)`, then for EVERY `φ : I ⟶ B`, `φ' : I ⟶ B'`, and
EVERY `x : B × B'`, `coherentMarkedStraighteningProductComparison φ φ' E E'` at `x` is an
`absoluteCartesianEquivalences`! -/
theorem coherentMarkedStraighteningProductComparison_edge_of_v₀v₀
    {B B' : SmallSimplicialCategory.{u}} (φ : intervalCat.{u} ⟶ B) (φ' : intervalCat.{u} ⟶ B')
    (E E' : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver)
    (hE' : E' = intervalFlatOver ∨ E' = intervalSharpOver)
    (h00 : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') (intervalV₀, intervalV₀)))
    (x : SimplicialCategoryProduct.obj B B') :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' E E') x) := by
  let i := SimplicialCategoryProduct.map φ φ'
  have htc := coherentMarkedStraighteningProductComparison_targetChange idI idI φ φ' E E'
  have ⟨h11, h01, h10⟩ := isIso_universal_edge_comparison_other_corners E E' hE hE'
  have hCofY := cofibrations_latchingComponentMap_interval E E' hE hE'
  have hExt : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend i).map
          (coherentMarkedStraighteningProductComparison idI idI E E')) x) :=
    absoluteCartesianEquivalences_extend_of_IProdI i
      (coherentMarkedStraighteningProductComparison idI idI E E') h11 h01 h10 hCofY h00 x
  have : IsIso (MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ'
      ((coherentMarkedStraighteningFunctor idI).obj E)
      ((coherentMarkedStraighteningFunctor idI).obj E')) :=
    isIso_extendExteriorProductComparison_interval φ φ' E E'
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ'
        ((coherentMarkedStraighteningFunctor idI).obj E)
        ((coherentMarkedStraighteningFunctor idI).obj E')) x) :=
    (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap
        ((coherentMarkedStraighteningTargetChange idI φ).inv.app E)
        ((coherentMarkedStraighteningTargetChange idI φ').inv.app E')) x) := by
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningTargetChange idI φ).inv.app E) x.1) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x.1).map_isIso
        ((coherentMarkedStraighteningTargetChange idI φ).inv.app E)
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningTargetChange idI φ').inv.app E') x.2) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x.2).map_isIso
        ((coherentMarkedStraighteningTargetChange idI φ').inv.app E')
    exact isIso_component_exteriorProductMap _ _ x.1 x.2
  have hLHS : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend i).map
            (coherentMarkedStraighteningProductComparison idI idI E E') ≫
          MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ' _ _ ≫
          MarkedSimplicialPresheafDiagram.exteriorProductMap
            ((coherentMarkedStraighteningTargetChange idI φ).inv.app E)
            ((coherentMarkedStraighteningTargetChange idI φ').inv.app E')) x) := by
    rw [MarkedSimplicialPresheafDiagram.component_comp,
      MarkedSimplicialPresheafDiagram.component_comp]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hExt
      (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _))
  rw [htc] at hLHS
  -- Simplify `idI ≫ φ = φ` and `idI ≫ φ' = φ'`!
  have hφ : idI ≫ φ = φ := Category.id_comp φ
  have hφ' : idI ≫ φ' = φ' := Category.id_comp φ'
  have hRHS : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison (idI ≫ φ) (idI ≫ φ') E E') x) := by
    rw [MarkedSimplicialPresheafDiagram.component_comp,
      MarkedSimplicialPresheafDiagram.component_comp] at hLHS
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningTargetChange (exteriorProductLabel idI idI)
          (SimplicialCategoryProduct.map φ φ')).inv.app
            ((MarkedSSet.exteriorProduct E').obj E)) x) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
    have hlabel : exteriorProductLabel (idI ≫ φ) (idI ≫ φ') = exteriorProductLabel idI idI ≫ i := by
      apply simCatProd_hom_ext
      · dsimp only [exteriorProductLabel, i]
        rw [SimplicialCategoryProduct.pair_π₁, Category.assoc, SimplicialCategoryProduct.map_π₁,
          SimplicialCategoryProduct.pair_π₁_assoc, Category.assoc]
      · dsimp only [exteriorProductLabel, i]
        rw [SimplicialCategoryProduct.pair_π₂, Category.assoc, SimplicialCategoryProduct.map_π₂,
          SimplicialCategoryProduct.pair_π₂_assoc, Category.assoc]
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((straighteningLabelEqIso hlabel).inv.app
            ((MarkedSSet.exteriorProduct E').obj E)) x) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
    have h2 := MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _) hLHS
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _) h2
  cases hφ; cases hφ'
  exact hRHS

end IProdILatching

end

end HigherToposTheory
